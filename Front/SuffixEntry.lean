import Front.HiddenProgram
import Front.WordScan

namespace Front

def orderedLabel {X : Type} [DecidableEq X] {n : ℕ} (c : X ≃ Fin n) :=
  labelSet (fun x ↦ (c x).val) (serial c id)

theorem suffixEntry_spec {X : Type} [DecidableEq X] {h l : ℕ}
    (c : X ≃ Fin (h + l)) (cut : X ≃ Fin h ⊕ Fin l)
    (right : ∀ i, (c (cut.symm (.inr i))).val = h + i.val) (U : Finset X) :
    suffixEntry h l (orderedLabel c U) =
      labelSet Fin.val (List.finRange l) (U.map cut.toEmbedding).toRight := by
  have test (i : Fin l) : decide (h + i.val ∈ orderedLabel c U) =
      decide (i ∈ (U.map cut.toEmbedding).toRight) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, ← right i, orderedLabel,
      mem_labelSet (fun x ↦ (c x).val) (serial c id) (fun _ _ e ↦ c.injective (Fin.ext e))
        (serial_onto c) (cut.symm (.inr i)) U, Finset.mem_toRight]
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨cut.symm (.inr i), hi, cut.apply_symm_apply _⟩
    · intro hi
      obtain ⟨x, hx, eq⟩ := Finset.mem_map.mp hi
      have he : x = cut.symm (.inr i) := cut.injective (eq.trans (cut.apply_symm_apply _).symm)
      exact he ▸ hx
  rw [suffixEntry, ← coordList l]
  unfold labelSet
  generalize List.finRange l = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, test i]
    by_cases hi : i ∈ (U.map cut.toEmbedding).toRight <;> simp [hi, ih]

end Front
