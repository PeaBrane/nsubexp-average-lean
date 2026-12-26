import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff

/-! The selector identity in Kintali, Lemma 5.1, pp. 21–22.
Fix the decoded tuple. The two tables F and G can take arbitrary values in a ring.
-/

namespace Front

open Finset

variable {E I R : Type*} [DecidableEq E] [Fintype I] [Ring R]

/-- The output selector meets both directed differences of every pair of distinct masks. -/
def SelectorAdmissible (W : I → Finset E) (C : Finset E) : Prop :=
  ∀ i j : I, i ≠ j → ∃ e ∈ C, e ∈ W j ∧ e ∉ W i

variable (S : Finset (Finset E)) (W : I → Finset E) (F G : Finset E → I → R)

def pairLeft (U : Finset E) : R :=
  ∑ i, ∑ x ∈ S, if x ∩ W i = U then F x i else 0

def pairRight (V : Finset E) : R :=
  ∑ i, ∑ y ∈ S, if y \ W i = V then G y i else 0

def pairCorrection (C : Finset E) : R :=
  ∑ i, ∑ x ∈ S, ∑ y ∈ S,
    if (x ∩ W i = C ∩ W i ∧ y \ W i = C \ W i) ∧ x ≠ y then F x i * G y i else 0

private theorem pair_split {x y C T : Finset E} (hx : x ∩ T ⊆ C) :
    y \ T = C \ (x ∩ T) ↔ x ∩ T = C ∩ T ∧ y \ T = C \ T := by
  constructor
  · intro h
    have heq : x ∩ T = C ∩ T := by
      apply Finset.Subset.antisymm
      · intro e he
        exact mem_inter.mpr ⟨hx he, (mem_inter.mp he).2⟩
      · intro e he
        by_contra hne
        have hy : e ∈ y \ T := by
          rw [h]
          exact mem_sdiff.mpr ⟨(mem_inter.mp he).1, hne⟩
        exact (mem_sdiff.mp hy).2 (mem_inter.mp he).2
    exact ⟨heq, by rw [h, heq, Finset.sdiff_inter_self_left]⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, Finset.sdiff_inter_self_left, h₂]

/-- At an admissible selector, subset convolution matches the two indices exactly. -/
theorem pair_expansion (C : Finset E) (ha : SelectorAdmissible W C) :
    (∑ U ∈ C.powerset, pairLeft S W F U * pairRight S W G (C \ U)) =
      ∑ i, ∑ x ∈ S, ∑ y ∈ S,
        if x ∩ W i = C ∩ W i ∧ y \ W i = C \ W i then F x i * G y i else 0 := by
  simp only [pairLeft, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_powerset]
  by_cases hx : x ∩ W i ⊆ C
  · rw [if_pos hx, pairRight, sum_eq_single_of_mem i (mem_univ _)]
    · rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [mul_ite, mul_zero, pair_split (y := y) hx]
    · intro j _ hji
      refine sum_eq_zero fun y _ ↦ if_neg ?_
      intro hy
      obtain ⟨e, he, hj, hi⟩ := ha i j (Ne.symm hji)
      have hmem : e ∈ y \ W j := by
        rw [hy]
        exact mem_sdiff.mpr ⟨he, fun h ↦ hi (mem_inter.mp h).2⟩
      exact (mem_sdiff.mp hmem).2 hj
  · rw [if_neg hx]
    symm
    refine sum_eq_zero fun y _ ↦ if_neg ?_
    rintro ⟨h, _⟩
    apply hx
    rw [h]
    exact inter_subset_left

/-- Subtracting the different-selector terms leaves precisely the shared-index product sum. -/
theorem pair_identity (C : Finset E) (ha : SelectorAdmissible W C) (hC : C ∈ S) :
    (∑ U ∈ C.powerset, pairLeft S W F U * pairRight S W G (C \ U)) -
      pairCorrection S W F G C = ∑ i, F C i * G C i := by
  rw [pair_expansion S W F G C ha, pairCorrection, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib, sum_eq_single_of_mem C hC]
  · rw [← sum_sub_distrib, sum_eq_single_of_mem C hC]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
  · intro x _ hx
    rw [← sum_sub_distrib]
    refine sum_eq_zero fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst y
      have hbad : ¬(x ∩ W i = C ∩ W i ∧ x \ W i = C \ W i) := by
        rintro ⟨h₁, h₂⟩
        apply hx
        calc
          x = x \ W i ∪ x ∩ W i := (Finset.sdiff_union_inter x (W i)).symm
          _ = C := by rw [h₁, h₂, Finset.sdiff_union_inter]
      simp [hbad]
    · simp [hxy]

end Front
