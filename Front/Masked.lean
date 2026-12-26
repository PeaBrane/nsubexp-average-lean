import Front.Node

namespace Front

/-- Rejected terms keep their index and use constant zero factors. -/
theorem present_mask {I X J R : Type} [Fintype I] [Nonempty I] [Fintype X] [Fintype J]
    [CommRing R] {s : ℕ} (hs : s ≤ Fintype.card X) (test : J → Prop) [DecidablePred test]
    (g : J → I → Points I X → R)
    (hg : ∀ j, test j → ∃ U : Finset X, s ≤ U.card ∧ ∀ i, Omits i U (g j i)) :
    Presented J s (fun z ↦ ∑ j, if test j then ∏ i, g j i z else 0) := by
  refine ⟨fun j ↦ if test j then g j else fun _ _ ↦ 0, ?_, ?_⟩
  · intro j
    by_cases hj : test j
    · simpa only [if_pos hj] using hg j hj
    · simp only [if_neg hj]
      exact ⟨Finset.univ, by simpa only [Finset.card_univ] using hs,
        fun i ↦ Omits.const i Finset.univ 0⟩
  · intro z
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : test j
    · simp only [if_pos hj]
    · simp only [if_neg hj]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary I)) rfl

end Front
