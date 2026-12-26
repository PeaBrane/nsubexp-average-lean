import SumsOfProducts.Formulas

/-! # A power-of-two block count for logarithmic-depth formulas -/

namespace SumsOfProducts

open Filter Real

/-- The largest power of two whose 64th power is at most `n`, for positive `n`. -/
def blockCount (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n / 64)

theorem tendsto_blockCount : Tendsto blockCount atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (64 * m))] with n hn
  have hlog : 64 * m ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  unfold blockCount
  exact le_trans (show m ≤ Nat.log 2 n / 64 by omega) Nat.lt_two_pow_self.le

/-- A constant number of layers suffices, with the doubled input length polynomial in `K`. -/
theorem block_scale (d : ℝ) : ∃ r A : ℕ, ∀ᶠ n : ℕ in atTop,
    let K := blockCount n
    K ≤ 2 * n ∧ 2 * n ≤ K ^ A ∧ r ≤ A ∧
      d * Real.logb 2 n ≤ ((r * (Nat.log 2 n / 64) : ℕ) : ℝ) := by
  refine ⟨⌈d⌉₊ * 129, ⌈d⌉₊ * 129 + 129, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ 64)] with n hn
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog : 64 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have lower : blockCount n ≤ n := by
    unfold blockCount
    refine le_trans ?_ (Nat.pow_log_le_self 2 pos.ne')
    exact Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
  -- For q = ⌊log₂ n / 64⌋ ≥ 1, doubling n needs at most 64q + 65 ≤ 129q bits.
  have upper : 2 * n ≤ 2 ^ (129 * (Nat.log 2 n / 64)) := by
    refine (Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self one_lt_two n).le).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨lower.trans (by omega), ?_, by omega, ?_⟩
  · have bound : 2 * n ≤ blockCount n ^ 129 := by
      rw [blockCount, ← pow_mul, Nat.mul_comm _ 129]
      exact upper
    exact bound.trans (Nat.pow_le_pow_right (by unfold blockCount; positivity) (by omega))
  · have log_le : logb 2 n ≤ (129 * (Nat.log 2 n / 64) : ℕ) := by
      have h := (show n ≤ 2 * n by omega).trans upper
      exact (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 pos)).2 (by exact_mod_cast h)
    rw [mul_assoc, Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil d) log_le (logb_natCast_nonneg one_le_two n)
      (Nat.cast_nonneg _)

end SumsOfProducts
