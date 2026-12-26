import Front.Butterfly

namespace Front

open Finset

variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq X]

theorem leaf_volume {a : ℕ} (hj : Fintype.card J = 2 ^ a) (W : J → Finset X)
    (hw : ∀ j, a ≤ (W j).card) :
    (∑ j, (univ \ W j).powerset.card) ≤ 2 ^ Fintype.card X := by
  have pos : 0 < Fintype.card J := by rw [hj]; positivity
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp pos
  have ha : a ≤ Fintype.card X := (hw j₀).trans (card_le_univ _)
  calc
    _ ≤ ∑ _j : J, 2 ^ (Fintype.card X - a) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hw j) _)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, hj, ← pow_add, Nat.add_sub_of_le ha]

theorem subset_univ_sdiff_iff {U W : Finset X} : U ⊆ univ \ W ↔ Disjoint U W := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hx
    exact (mem_sdiff.mp (h hx)).2
  · intro h x hx
    exact mem_sdiff.mpr ⟨mem_univ _, h hx⟩

end Front
