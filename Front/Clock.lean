import Mathlib.Data.Nat.Size
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The certificate length leaves room for any fixed polynomial overhead. -/

namespace Front

open Filter

def certBits (n : ℕ) := 2 ^ (n - Nat.size (n + 1) ^ 2)

private theorem square_below_pow (k : ℕ) : (k + 7) ^ 2 < 2 ^ (k + 6) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (k + 8) ^ 2 < 2 ^ (k + 6 + 1)
    rw [Nat.pow_add_one 2 (k + 6)]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    omega

theorem saving (d e : ℕ) :
    ∀ᶠ n : ℕ in atTop, certBits n * (n + 2) ^ d ≤ 2 ^ n / (n + 1) ^ (e + 1) := by
  filter_upwards [eventually_ge_atTop (2 ^ (6 + d + e) : ℕ)] with n hn
  let s := Nat.size (n + 1)
  have hs : 6 + d + e < s := Nat.lt_size.mpr (hn.trans (Nat.le_succ n))
  have hsq : s ^ 2 ≤ n := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k + 7 := ⟨s - 7, by omega⟩
    have low : 2 ^ (k + 6) ≤ n + 1 := Nat.lt_size.mp (show k + 6 < s by omega)
    rw [hk]
    exact Nat.le_of_lt_succ ((square_below_pow k).trans_le low)
  have high : n + 2 ≤ 2 ^ s := Nat.lt_size_self (n + 1)
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n)), Nat.mul_assoc]
  calc
    _ ≤ certBits n * ((2 ^ s) ^ d * (2 ^ s) ^ (e + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left high d)
        (Nat.pow_le_pow_left ((Nat.le_succ (n + 1)).trans high) (e + 1)))
    _ = certBits n * 2 ^ (s * (d + (e + 1))) := by rw [← Nat.pow_add, ← Nat.pow_mul]
    _ ≤ certBits n * 2 ^ (s ^ 2) := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left s (by omega)
    _ = 2 ^ n := by
      change 2 ^ (n - s ^ 2) * 2 ^ (s ^ 2) = 2 ^ n
      rw [← Nat.pow_add, Nat.sub_add_cancel hsq]

end Front
