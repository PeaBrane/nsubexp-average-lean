import Front.Volume

/-! A binary ball of quarter radius has exponentially small density at every length. -/

namespace Front

open Code Finset

private theorem weighted_quarter (m : ℕ) :
    2 ^ (m - m / 4) * ballVolume 2 m (m / 4) ≤ 3 ^ m := by
  rw [ballVolume_two, mul_sum]
  calc
    _ ≤ ∑ j ∈ range (m / 4 + 1), 2 ^ (m - j) * m.choose j := by
      refine sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
      exact Nat.sub_le_sub_left (Nat.le_of_lt_succ (mem_range.1 hj)) m
    _ ≤ ∑ j ∈ range (m + 1), 2 ^ (m - j) * m.choose j :=
      sum_le_sum_of_subset fun j hj ↦
        mem_range.2 ((mem_range.1 hj).trans_le (Nat.succ_le_succ (Nat.div_le_self m 4)))
    _ = 3 ^ m := by
      simpa only [one_pow, one_mul, Nat.cast_id] using (add_pow (1 : ℕ) 2 m).symm

/-- Raising to the eighth power lets us use the integer comparison `3 ^ 8 ≤ 2 ^ 13`. -/
theorem ball_volume_decay (m b : ℕ) (hb : 8 * b ≤ m) :
    2 ^ b * Code.ballVolume 2 m (m / 4) ≤ 2 ^ m := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ (m - m / 4) by positivity)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left (2 ^ b) (weighted_quarter m)).trans ?_
  apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).1
  calc
    _ = 2 ^ (b * 8) * (3 ^ 8) ^ m := by rw [mul_pow, pow_mul, pow_right_comm 3 m 8]
    _ ≤ 2 ^ (b * 8) * (2 ^ 13) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) m)
    _ = 2 ^ (b * 8 + 13 * m) := by rw [pow_add, pow_mul 2 13 m]
    _ ≤ 2 ^ ((m - m / 4 + m) * 8) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ (m - m / 4) * 2 ^ m) ^ 8 := by rw [pow_mul, pow_add]

end Front
