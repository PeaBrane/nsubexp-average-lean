import Jet.Parameters
import Jet.ReconCost
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Params

/-! Logarithmic bounds on the depth added by De Morgan reconstruction. -/

namespace Jet
open Cslib.Complexity.DepthPreservingBFNW.Internal

private theorem fits_size (x : ℕ) : x ≤ 2 ^ logSize x :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le

private theorem fits_mul {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem fits_sq {x a : ℕ} (hx : x ≤ 2 ^ a) : x ^ 2 ≤ 2 ^ (a * 2) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx 2

private theorem fits_add {x a : ℕ} (hx : x ≤ 2 ^ a) (c : ℕ) : x + c ≤ 2 ^ (a + c) := by
  induction c with
  | zero => exact hx
  | succ c ih =>
    rw [Nat.add_succ, Nat.add_succ, pow_succ]
    have h : 1 ≤ 2 ^ (a + c) := Nat.one_le_pow _ _ (by decide)
    omega

/-- Keep the input length separate from the field width and degree. This covers
both the BFNW parameters and the odd lengths with input length v * w. -/
private theorem dm_overhead {k m w d a b e f : ℕ}
    (hk : k ≤ 2 ^ a) (hm : m ≤ 2 ^ b) (hw : w ≤ 2 ^ e) (hd : d + 1 ≤ 2 ^ f) :
    (majorityCost (3 * (24 * m) ^ 2 * (12 * w * (d + 1)) ^ 2 + 1) + 2) + 5 +
      parityCost ((d + 1) * w) + majorityCost (4 * k + 3) ≤
      1000 + 23 * a + 46 * b + 184 * (e + f) := by
  have hs := fits_mul (by decide : 24 ≤ 2 ^ 5) hm
  have hδ := fits_mul (fits_mul (by decide : 12 ≤ 2 ^ 4) hw) hd
  have ht := fits_mul (fits_mul (by decide : 3 ≤ 2 ^ 2) (fits_sq hs)) (fits_sq hδ)
  have hmaj := Nat.clog_le_of_le_pow (fits_add (fits_add ht 1) 2)
  have hpar := Nat.clog_le_of_le_pow (fits_add (fits_sq (fits_add (fits_mul hd hw) 1)) 1)
  have hlast := Nat.clog_le_of_le_pow
    (fits_add (fits_add (fits_mul (by decide : 4 ≤ 2 ^ 2) hk) 3) 2)
  unfold majorityCost parityCost
  omega

theorem recon_le (k m : ℕ) : reconCost k m ≤ 100000 * (logSize k + logSize m) := by
  have hk := fits_add (fits_size k) 2
  have hw := (bfnwW_le k).trans (fits_mul (by decide : 4 ≤ 2 ^ 2) hk)
  have hd := (bfnwD_add_one_le k).trans (fits_mul (by decide : 3 ≤ 2 ^ 2) (fits_sq hk))
  have h := dm_overhead (fits_size k) (fits_size m) hw hd
  unfold reconCost bfnwA bfnwTHc bfnwNDelta
  unfold logSize at h ⊢
  omega

private theorem odd_budget (v w d m : ℕ) (hv : 1 ≤ v) :
    1000 + 23 * (v + w) + 46 * m + 184 * (w + (d + 1)) ≤
      100000 * (v + w + d + m) := by
  omega

theorem odd_recon_le (v w d m : ℕ) :
    (majorityCost (3 * (24 * m) ^ 2 * (12 * w * (d + 1)) ^ 2 + 1) + 2) + 4 + 1 +
      parityCost ((d + 1) * w) + majorityCost (4 * (v * w) + 3) ≤
      100000 * (logSize v + logSize w + logSize d + logSize m) := by
  have h := dm_overhead (fits_mul (fits_size v) (fits_size w)) (fits_size m) (fits_size w)
    (fits_add (fits_size d) 1)
  rw [Nat.add_assoc _ 4 1]
  exact h.trans (odd_budget (logSize v) (logSize w) (logSize d) (logSize m) (Nat.succ_pos _))

end Jet
