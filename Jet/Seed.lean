import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Params
import Jet.Parameters

/-! BFNW amplification and seed lengths for an arbitrary pair of input and output lengths. -/

namespace Jet

open Filter Cslib.Complexity.DepthPreservingBFNW.Internal

private theorem log24_le (m : ℕ) : Nat.log 2 (24 * m) + 2 ≤ logSize m + 10 := by
  have hm : m ≤ 2 ^ logSize m := (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le
  have h : 24 * m ≤ 2 ^ (5 + logSize m) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide : 24 ≤ 2 ^ 5) hm
  have hl := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow Nat.one_lt_two] at hl
  omega

/-- The amplified input length grows at most linearly in the output bit length. -/
theorem bfnwNg_le (k m : ℕ) :
    bfnwNg k m ≤ (k + 3) ^ 20 * (logSize m + 10) := by
  have h0 : bfnwN0 k ≤ 4 * (k + 2) ^ 2 := by
    rw [bfnwN0, ← Nat.succ_mul]
    have hu : (bfnwU k).succ ≤ k + 2 := Nat.succ_le_succ (bfnwU_le k)
    exact (Nat.mul_le_mul hu (bfnwW_le k)).trans_eq (by ring)
  have hc : 576 ≤ (k + 3) ^ 15 :=
    (by decide : 576 ≤ 3 ^ 15).trans (Nat.pow_le_pow_left (by omega) 15)
  calc
    bfnwNg k m ≤ 144 * (k + 2) ^ 3 * (logSize m + 10) * (4 * (k + 2) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (bfnwNDelta_le k) (log24_le m)) h0
    _ = 576 * (k + 2) ^ 5 * (logSize m + 10) := by ring
    _ ≤ (k + 3) ^ 15 * (k + 3) ^ 5 * (logSize m + 10) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) 5))
    _ = _ := by rw [← pow_add]

/-- A seed bound independent of any polynomial relation between the two lengths. -/
theorem bfnwSeed_le (k m : ℕ) :
    bfnwSeed k m ≤ (k + 3) ^ 45 * (logSize m + 10) ^ 2 := by
  have hs : bfnwNg k m ^ 2 ≤ (k + 3) ^ 40 * (logSize m + 10) ^ 2 := by
    have h := Nat.pow_le_pow_left (bfnwNg_le k m) 2
    rw [mul_pow, ← pow_mul] at h
    exact h
  have hp : 1 ≤ (k + 3) ^ 40 * (logSize m + 10) ^ 2 :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  have hc : 11 ≤ (k + 3) ^ 5 :=
    (by decide : 11 ≤ 3 ^ 5).trans (Nat.pow_le_pow_left (by omega) 5)
  calc
    bfnwSeed k m ≤ 11 * ((k + 3) ^ 40 * (logSize m + 10) ^ 2) := by
      unfold bfnwSeed
      omega
    _ ≤ (k + 3) ^ 5 * ((k + 3) ^ 40 * (logSize m + 10) ^ 2) := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- One threshold works for every pair of lengths admitted by the sampler. -/
theorem eventually_bfnwSeed_le :
    ∀ᶠ h : ℕ in atTop, ∀ k m : ℕ, k ≤ 2 * h → logSize m ≤ h → bfnwSeed k m ≤ h ^ 55 := by
  refine (eventually_ge_atTop (729 : ℕ)).mono ?_
  intro h hh k m hk hm
  have hc : 3 ^ 45 * 2 ^ 2 ≤ h ^ 8 :=
    (by decide : 3 ^ 45 * 2 ^ 2 ≤ (729 : ℕ) ^ 8).trans (Nat.pow_le_pow_left hh 8)
  calc
    bfnwSeed k m ≤ (k + 3) ^ 45 * (logSize m + 10) ^ 2 := bfnwSeed_le k m
    _ ≤ (3 * h) ^ 45 * (2 * h) ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 45) (Nat.pow_le_pow_left (by omega) 2)
    _ = (3 ^ 45 * 2 ^ 2) * (h ^ 45 * h ^ 2) := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm]
    _ ≤ h ^ 8 * (h ^ 45 * h ^ 2) := Nat.mul_le_mul_right _ hc
    _ = h ^ 55 := by rw [← pow_add, ← pow_add]

end Jet
