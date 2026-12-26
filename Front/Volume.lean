import Shared.Algebra.Codes.Volume

/-! An integer bound for the volume of a binary Hamming ball of relative radius one quarter. -/

namespace Front

open Code Finset

private theorem weighted_ball_le {n r : ℕ} (hr : r ≤ n) :
    2 ^ (n - r) * ballVolume 2 n r ≤ 3 ^ n := by
  rw [ballVolume_two, mul_sum]
  calc
    _ ≤ ∑ j ∈ range (r + 1), 2 ^ (n - j) * n.choose j := by
      refine sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
      exact Nat.sub_le_sub_left (Nat.le_of_lt_succ (mem_range.1 hj)) n
    _ ≤ ∑ j ∈ range (n + 1), 2 ^ (n - j) * n.choose j :=
      sum_le_sum_of_subset fun j hj ↦ mem_range.2 ((mem_range.1 hj).trans_le (Nat.succ_le_succ hr))
    _ = 3 ^ n := by
      simpa only [one_pow, one_mul, Nat.cast_id] using (add_pow (1 : ℕ) 2 n).symm

/-- At length `64 * (a + 1)`, a ball of quarter radius occupies at most a `2⁻ᵃ` fraction. -/
theorem ballVolume_quarter (a : ℕ) :
    2 ^ a * ballVolume 2 (64 * (a + 1)) (16 * (a + 1)) ≤ 2 ^ (64 * (a + 1)) := by
  let k := a + 1
  have h : 2 ^ (48 * k) * ballVolume 2 (64 * k) (16 * k) ≤ 3 ^ (64 * k) := by
    rw [show 48 * k = 64 * k - 16 * k by omega]
    exact weighted_ball_le (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ (48 * k) by positivity)
  calc
    _ = 2 ^ a * (2 ^ (48 * k) * ballVolume 2 (64 * k) (16 * k)) := mul_left_comm _ _ _
    _ ≤ 2 ^ k * 3 ^ (64 * k) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_succ a)) h
    _ = (2 * 3 ^ 64) ^ k := by rw [mul_pow, pow_mul]
    _ ≤ (2 ^ 48 * 2 ^ 64) ^ k := Nat.pow_le_pow_left (by decide) k
    _ = 2 ^ (48 * k) * 2 ^ (64 * k) := by rw [mul_pow, ← pow_mul, ← pow_mul]

end Front
