import Shared.Algebra.Codes.GilbertVarshamov

namespace Front

/-- Select a prescribed number of binary words from a Gilbert packing. -/
theorem binary_packing {m n r : ℕ} (h : m * Code.ballVolume 2 n r ≤ 2 ^ n) :
    ∃ f : Fin m → Fin n → Bool, ∀ i j, i ≠ j → r ≤ hammingDist (f i) (f j) := by
  classical
  obtain ⟨C, hdist, hcard⟩ := Code.gilbert (Fin n) Bool r
  have hcover : 2 ^ n ≤ Nat.card C * Code.ballVolume 2 n r := by
    simpa using hcard
  have enough : m ≤ Nat.card C :=
    Nat.le_of_mul_le_mul_right (h.trans hcover) (Code.ballVolume_pos 2 n r)
  obtain ⟨e⟩ : Nonempty (Fin m ↪ C) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact enough)
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ ?_⟩
  have hne : (e i).1 ≠ (e j).1 := fun heq ↦ hij (e.injective (Subtype.ext heq))
  have hd : (r : ℝ) ≤ hammingDist (e i).1 (e j).1 :=
    (le_add_of_nonneg_right zero_le_one).trans (hdist _ (e i).2 _ (e j).2 hne)
  exact Nat.cast_le.mp hd

/-- Masks of length `64 * (a + 1)` with pairwise relative distance at least one quarter. -/
theorem code_packing (a : ℕ)
    (h : 2 ^ a * Code.ballVolume 2 (64 * (a + 1)) (16 * (a + 1)) ≤ 2 ^ (64 * (a + 1))) :
    ∃ f : Fin (2 ^ a) → Fin (64 * (a + 1)) → Bool,
      ∀ i j, i ≠ j → 16 * (a + 1) ≤ hammingDist (f i) (f j) :=
  binary_packing h

end Front
