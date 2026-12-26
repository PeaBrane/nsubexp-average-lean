import Front.GateRank

namespace Front

open SumsOfProducts

/-- A single coordinate can be read by a factor whose hidden block misses it. -/
theorem coord_rank {p K : ℕ} {B : Fin K → Set (Fin p)} (hK : 2 ≤ K)
    (hB : DisjointBlocks B) (j : Fin p) :
    Few B 1 (fun z ↦ bitInt (decide (z j = 1))) := by
  have avoid : ∃ k, j ∉ B k := by
    let a : Fin K := ⟨0, by omega⟩
    let b : Fin K := ⟨1, hK⟩
    have hab : a ≠ b := fun e ↦ Nat.zero_ne_one (congrArg Fin.val e)
    by_cases hj : j ∈ B a
    · exact ⟨b, fun hb ↦ Set.disjoint_left.mp (hB hab) hj hb⟩
    · exact ⟨a, hj⟩
  obtain ⟨k, hk⟩ := avoid
  let g (i : Fin K) (z : Fin p → 𝔽₂) := if i = k then bitInt (decide (z j = 1)) else 1
  refine ⟨1, le_rfl, fun _ ↦ g, ?_, ?_⟩
  · intro _ i x y hxy
    by_cases hi : i = k
    · subst i
      simp [g, hxy j hk]
    · simp [g, hi]
  · intro z
    have e : ∏ i, g i z = bitInt (decide (z j = 1)) := by
      rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ k)]
      · simp [g]
      · intro i _ hi
        simp [g, hi]
    simp [e]

end Front
