import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic

/-! # Ranked subset convolution over a commutative ring -/

namespace Front

open Finset

variable {α R : Type*} [CommRing R]

/-- The rank-i part of the subset zeta transform of f at T. -/
def rankedZeta (f : Finset α → R) (i : ℕ) (T : Finset α) : R :=
  ∑ A ∈ T.powersetCard i, f A

variable [DecidableEq α] {S T U : Finset α}

private theorem rankedZeta_subset (h : T ⊆ S) (f : Finset α → R) (i : ℕ) :
    rankedZeta f i T = ∑ A ∈ S.powersetCard i, if A ⊆ T then f A else 0 := by
  have he : (S.powersetCard i).filter (· ⊆ T) = T.powersetCard i := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun hA ↦ ⟨hA.2, hA.1.2⟩, fun hA ↦ ⟨⟨Finset.Subset.trans hA.1 h, hA.2⟩, hA.1⟩⟩
  rw [← sum_filter, he, rankedZeta]

-- A point missing from U pairs terms of opposite sign.
private theorem mobius_cover (h : U ⊆ S) (z : R) :
    (∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * (if U ⊆ T then z else 0)) =
      if U = S then z else 0 := by
  by_cases he : U = S
  · subst U
    rw [sum_eq_single_of_mem S (mem_powerset_self S)]
    · simp
    · intro T hT hne
      have hn : ¬ S ⊆ T := fun ht ↦ hne (Finset.Subset.antisymm (mem_powerset.mp hT) ht)
      simp [hn]
  rw [if_neg he]
  have hn : ¬ S ⊆ U := fun hs ↦ he (Finset.Subset.antisymm h hs)
  obtain ⟨a, ha, hu⟩ := Finset.not_subset.mp hn
  have hs := sum_powerset_insert (notMem_erase a S)
    (fun T ↦ (-1 : R) ^ (S.card - T.card) * (if U ⊆ T then z else 0))
  rw [insert_erase ha] at hs
  rw [hs, ← sum_add_distrib]
  refine sum_eq_zero fun T hT ↦ ?_
  have ht := mem_powerset.mp hT
  have haT := notMem_mono ht (notMem_erase a S)
  have hlt : T.card + 1 ≤ S.card :=
    (Nat.succ_le_succ (card_le_card ht)).trans_eq (card_erase_add_one ha)
  rw [card_insert_of_notMem haT,
    show S.card - T.card = S.card - (T.card + 1) + 1 by omega, pow_succ]
  simp only [subset_insert_iff_of_notMem hu, mul_neg_one, neg_mul, neg_add_cancel]

private theorem rank_slice (S : Finset α) (f g : Finset α → R) (i : ℕ) :
    (∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) *
      (rankedZeta f i T * rankedZeta g (S.card - i) T)) =
    ∑ A ∈ S.powersetCard i, f A * g (S \ A) := by
  calc
    _ = ∑ T ∈ S.powerset, ∑ A ∈ S.powersetCard i, ∑ B ∈ S.powersetCard (S.card - i),
        (-1 : R) ^ (S.card - T.card) * (if A ∪ B ⊆ T then f A * g B else 0) := by
      refine sum_congr rfl fun T hT ↦ ?_
      have ht := mem_powerset.mp hT
      rw [rankedZeta_subset ht f, rankedZeta_subset ht g, sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
      by_cases ha : A ⊆ T <;> by_cases hb : B ⊆ T <;> simp [union_subset_iff, ha, hb]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun A hA ↦ ?_
      obtain ⟨ha, hca⟩ := mem_powersetCard.mp hA
      have hc : (S \ A).card = S.card - i := by rw [card_sdiff_of_subset ha, hca]
      have hm : S \ A ∈ S.powersetCard (S.card - i) := mem_powersetCard.mpr ⟨sdiff_subset, hc⟩
      rw [sum_comm, sum_eq_single_of_mem (S \ A) hm]
      · rw [union_sdiff_of_subset ha, mobius_cover (Finset.Subset.refl S), if_pos rfl]
      intro B hB hne
      obtain ⟨hb, hcb⟩ := mem_powersetCard.mp hB
      have hn : A ∪ B ≠ S := by
        intro he
        have hsub : S \ A ⊆ B := by
          rw [← he, union_sdiff_left]
          exact sdiff_subset
        exact hne (eq_of_subset_of_card_le hsub (by rw [hcb, hc])).symm
      rw [mobius_cover (union_subset ha hb), if_neg hn]

/-- Möbius inversion selects pairs covering S. Total rank |S| forces disjointness. -/
theorem ranked_subset_convolution (S : Finset α) (f g : Finset α → R) :
    (∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) *
      ∑ i ∈ range (S.card + 1), rankedZeta f i T * rankedZeta g (S.card - i) T) =
    ∑ A ∈ S.powerset, f A * g (S \ A) := by
  simp only [mul_sum]
  rw [sum_comm, sum_powerset S (fun A ↦ f A * g (S \ A))]
  exact sum_congr rfl fun i _ ↦ rank_slice S f g i

end Front
