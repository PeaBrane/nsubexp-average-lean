import Front.Pairs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-! Counting admissible selectors for the pairing identity in Kintali, Lemma 5.1. -/

namespace Front

open Finset

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

/-- Each directed difference excludes at most a fraction 2⁻ᵏ of the subsets.
Under the stated size bound, at least half the subsets meet all the differences. -/
theorem exists_admissible_selectors (W : I → Finset E) {k : ℕ}
    (hk : 1 ≤ k) (hd : k ≤ Fintype.card E)
    (hsep : ∀ i j : I, i ≠ j → k ≤ (W j \ W i).card)
    (hsize : 2 * Fintype.card I ^ 2 ≤ 2 ^ k) :
    ∃ S : Finset (Finset E), 2 ^ (Fintype.card E - 1) ≤ S.card ∧
      ∀ C ∈ S, SelectorAdmissible W C := by
  classical
  let pairs := (univ : Finset (I × I)).filter fun p ↦ p.1 ≠ p.2
  let misses (p : I × I) := (univ \ (W p.2 \ W p.1)).powerset
  have hmiss (p : I × I) (hp : p ∈ pairs) :
      (misses p).card ≤ 2 ^ (Fintype.card E - k) := by
    have h := hsep p.1 p.2 (mem_filter.mp hp).2
    dsimp only [misses]
    rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h _)
  have hpairs : pairs.card ≤ Fintype.card I ^ 2 := by
    calc
      pairs.card ≤ (univ : Finset (I × I)).card := card_filter_le _ _
      _ = _ := by rw [card_univ, Fintype.card_prod, pow_two]
  let bad := pairs.biUnion misses
  have hbad : 2 * bad.card ≤ 2 ^ Fintype.card E := by
    calc
      2 * bad.card ≤ 2 * (pairs.card * 2 ^ (Fintype.card E - k)) :=
        Nat.mul_le_mul_left 2 (card_biUnion_le_card_mul pairs misses _ hmiss)
      _ = 2 * pairs.card * 2 ^ (Fintype.card E - k) := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ k * 2 ^ (Fintype.card E - k) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 hpairs).trans hsize)
      _ = _ := by rw [← pow_add, Nat.add_comm k, Nat.sub_add_cancel hd]
  refine ⟨(univ : Finset E).powerset \ bad, ?_, ?_⟩
  · have hhalf : (2 : ℕ) ^ Fintype.card E = 2 * 2 ^ (Fintype.card E - 1) := by
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (hk.trans hd)]
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_powerset, card_univ]
    omega
  · intro C hC i j hij
    by_contra h
    apply (mem_sdiff.mp hC).2
    refine mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩
    apply mem_powerset.mpr
    intro e he
    exact mem_sdiff.mpr ⟨mem_univ _, fun hdiff ↦ h ⟨e, he, mem_sdiff.mp hdiff⟩⟩

end Front
