import Front.Bounds

namespace Front

open SumsOfProducts Filter

theorem six_coordinates : ∀ᶠ p : ℕ in atTop,
    let K := blockCount p
    let L := p / (2 * K)
    2 ^ 16 * K ^ 11 * (6 * K ^ 2) ≤ L ∧ K * L ≤ p - K ^ 2 ∧ K ^ 2 ≤ p := by
  filter_upwards [tendsto_blockCount.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with p hk hp
  let k := blockCount p
  let L := p / (2 * k)
  have h : 2 ≤ k := hk
  have scale : k ^ 64 ≤ p := by
    dsimp only [k, blockCount]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ 64)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have free : 2 * k ^ 2 ≤ p := calc
    _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ h
    _ = k ^ 3 := (pow_succ' k 2).symm
    _ ≤ k ^ 64 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ p := scale
  have used : 2 * (k * L) ≤ p := by
    rw [← mul_assoc, mul_comm]
    exact Nat.div_mul_le_self p (2 * k)
  change 2 ^ 16 * k ^ 11 * (6 * k ^ 2) ≤ L ∧ k * L ≤ p - k ^ 2 ∧ k ^ 2 ≤ p
  refine ⟨?_, by omega, by omega⟩
  have low : 2 ^ 16 * 12 ≤ k ^ 50 :=
    (by decide : (2 : ℕ) ^ 16 * 12 ≤ 2 ^ 50).trans (Nat.pow_le_pow_left h 50)
  apply (Nat.le_div_iff_mul_le (show 0 < 2 * k by omega)).2
  calc
    _ = 2 ^ 16 * 12 * k ^ 14 := by ring
    _ ≤ k ^ 50 * k ^ 14 := Nat.mul_le_mul_right _ low
    _ = k ^ 64 := (pow_add _ 50 14).symm
    _ ≤ p := scale

end Front
