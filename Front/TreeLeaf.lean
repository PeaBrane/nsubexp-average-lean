import Front.TreeBudget
import Front.LeafCompiler

namespace Front

variable {I X J : Type} [Fintype X] [DecidableEq X] [Fintype J]

theorem Network.base_rows (U : J → Finset X) (i : I) (unique : ∀ j, j = i)
    (xs : List X) (once : xs.Nodup) (cover : ∀ j, j ∈ xs)
    (a : ℕ) (terms : Nat.card J = 2^a) (room : ∀ j, a ≤ (U j).card)
    {D : ℕ} (small : Nat.card (Points I X) ≤ 2^D) :
    (Network.base i xs U).HasRows D 0 := by
  have len : xs.length = Fintype.card X := by
    have allX : xs.toFinset = Finset.univ := by
      ext x
      simp [cover x]
    rw [← List.toFinset_card_of_nodup once, allX, Finset.card_univ]
  let cs := buildLeaf (leafData U (Fintype.equivFin X) xs (Fintype.equivFin J)
    (2 ^ Fintype.card X))
  obtain ⟨n, e, out, _, bound, _, _, depth, width, impl⟩ :=
    buildLeaf_spec U (Fintype.equivFin X) xs (Fintype.equivFin J) (2 ^ Fintype.card X)
      len cover le_rfl a terms room i unique
  have count : Nat.card (Points I X) = 2 ^ Fintype.card X := by
    rw [Nat.card_congr out, Nat.card_fin]
  rw [count] at small
  have dim := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp small
  have fits : FitsRows n (2 ^ Fintype.card X) (2 ^ Fintype.card X) cs :=
    ⟨bound, le_rfl, width⟩
  unfold Network.HasRows
  rw [count]
  refine ⟨cs, n, e, out, depth.le.trans ?_, fits.mono ?_, impl⟩
  · simp only [depthLimit, pow_zero, one_mul]
    omega
  · simp only [widthFactor, pow_zero, mul_one]
    omega

end Front
