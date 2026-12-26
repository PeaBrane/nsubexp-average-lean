import Front.Butterfly

namespace Front
open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

/-- A sequence of distinct updates sums over exactly the subsets of updated coordinates in U. -/
theorem layers_sum (c : R) (l : List X) (hl : l.Nodup) (f : Finset X → R) (U : Finset X) :
    runLayers c l f U = ∑ D ∈ (U ∩ l.toFinset).powerset, c ^ D.card * f (U \ D) := by
  induction l generalizing f with
  | nil => simp [runLayers]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    change runLayers c l (layer c i f) U = _
    rw [ih (f := layer c i f) hl', List.toFinset_cons]
    by_cases h : i ∈ U
    · have hins : U ∩ insert i l.toFinset = insert i (U ∩ l.toFinset) := by
        rw [insert_inter_distrib, insert_eq_of_mem h]
      have fresh : i ∉ U ∩ l.toFinset := by simp [hi]
      rw [hins, sum_powerset_insert fresh, ← sum_add_distrib]
      refine sum_congr rfl fun D hD ↦ ?_
      have hiD := notMem_mono (mem_powerset.mp hD) fresh
      have inU : i ∈ U \ D := mem_sdiff.mpr ⟨h, hiD⟩
      rw [layer, if_pos inU, card_insert_of_notMem hiD, sdiff_insert, pow_succ, mul_add, mul_assoc]
    · have hins : U ∩ insert i l.toFinset = U ∩ l.toFinset := by
        ext x
        by_cases hx : x = i
        · subst x
          simp [h]
        · simp [hx]
      rw [hins]
      refine sum_congr rfl fun D _ ↦ ?_
      have out : i ∉ U \ D := fun hiD ↦ h (mem_sdiff.mp hiD).1
      rw [layer, if_neg out]

end Front
