import Front.Bounds
import Front.Clock

namespace Front
open SumsOfProducts Filter

private theorem twice_size_le_blocks {n p : ℕ} (hn : 2 ^ 11 ≤ blockCount n) (hnp : n ≤ p) :
    2 * Nat.size (n + 1) ≤ blockCount p := by
  have hs : Nat.size (n + 1) ≤ (Nat.log 2 p).succ + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have hp := Nat.lt_pow_succ_log_self one_lt_two p
    omega
  have hq : 11 ≤ Nat.log 2 p / 64 := by
    have hmono := Nat.log_mono_right (b := 2) hnp
    by_contra! small
    have low : blockCount n ≤ 2 ^ 10 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 n / 64 ≤ 10 by omega)
    exact (by decide : ¬ (2 : ℕ) ^ 11 ≤ 2 ^ 10) (hn.trans low)
  let u := Nat.log 2 p / 64 - 11
  have hu : Nat.log 2 p / 64 = u + 11 := (Nat.sub_add_cancel hq).symm
  have hexp : u < 2 ^ u := Nat.lt_two_pow_self
  rw [blockCount, hu, pow_add, show (2 : ℕ) ^ 11 = 2048 by decide]
  omega

/-- The omitted coordinates pay for the padding, the polynomial overhead and
the square of the input bit length reserved by the certificate clock. -/
theorem slice_budget (c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p, n ≤ p → p ≤ n + c * Nat.log 2 (n + 2) →
      2 ^ (p - (blockCount p) ^ 2) * (n + 2) ^ d ≤ certBits n := by
  filter_upwards [tendsto_blockCount.eventually (eventually_ge_atTop (2 ^ 11)),
    eventually_ge_atTop ((2 : ℕ) ^ (c + d))] with n hk hn
  intro p hnp hp
  let s := Nat.size (n + 1)
  have large : c + d < s := Nat.lt_size.mpr (hn.trans (Nat.le_succ n))
  have high : n + 2 ≤ 2 ^ s := Nat.lt_size_self (n + 1)
  have hlog : Nat.log 2 (n + 2) ≤ s :=
    (Nat.log_mono_right (b := 2) high).trans_eq (Nat.log_pow one_lt_two s)
  have hc : c * Nat.log 2 (n + 2) ≤ s ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) hlog
  have hd : s * d ≤ s ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left s (by omega)
  have hK : (2 * s) ^ 2 ≤ (blockCount p) ^ 2 :=
    Nat.pow_le_pow_left (twice_size_le_blocks hk hnp) 2
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] at hK
  have fit : (blockCount p) ^ 2 ≤ p := by
    have pos : 0 < p := (Nat.pow_pos (by decide : 0 < 2)).trans_le (hn.trans hnp)
    rw [blockCount, ← pow_mul]
    refine le_trans ?_ (Nat.pow_log_le_self 2 pos.ne')
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ (p - (blockCount p) ^ 2) * (2 ^ s) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high d)
    _ = 2 ^ (p - (blockCount p) ^ 2 + s * d) := by rw [← pow_mul 2 s d, ← pow_add]
    _ ≤ 2 ^ (n - s ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)

end Front
