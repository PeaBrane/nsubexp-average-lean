import Jet.Active
import Jet.Tagged

/-! Both encoded lengths admit their full active inputs and meet the depth budgets. -/

namespace Jet.Chain

open Cslib.Complexity.DepthPreservingBFNW.Internal

theorem pow_le_evenLength (a h : ℕ) : 2 ^ a ≤ evenLength a h := by
  unfold evenLength encodeLength
  omega

theorem pow_le_oddLength (B h z m : ℕ) : 2 ^ B ≤ oddLength B h z m := by
  unfold oddLength encodeLength
  omega

private theorem index_bits_le (h t : ℕ) (ht : 1 ≤ t) : logSize h ≤ baseBits h t :=
  Nat.le_mul_of_pos_left _ (by omega : 0 < 128 * t)

private theorem overhead_le {d b K : ℕ} (hb : 0 < b) (hk : d + 2 ≤ K) :
    d * b + 2 ≤ K * b := by
  have h := Nat.mul_le_mul_right b hk
  rw [add_mul] at h
  omega

/-- The even tag has room for the schedule index and leaves enough input for amplification. -/
theorem even_code {h t K : ℕ} (hh : 100 ≤ h) (ht : 1 ≤ t)
    (cap : t ≤ Nat.log 2 (Nat.log 2 h)) (hk : 3 ≤ K) :
    let a := baseBits h t
    let b := sampleBits h t
    let n := evenLength a h
    h < 2 ^ a ∧ h ≤ n ∧ logSize n ≤ K * a ∧ bfnwNg (3 * (b + 1)) (2 ^ (b / K)) ≤ n := by
  dsimp only
  have ha := index_bits_le h t ht
  have hp : 0 < baseBits h t := lt_of_lt_of_le (Nat.succ_pos (Nat.log 2 h)) ha
  have htag : h < 2 ^ baseBits h t :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two h).trans_le (Nat.pow_le_pow_right Nat.two_pos ha)
  have hn := pow_le_evenLength (baseBits h t) h
  refine ⟨htag, htag.le.trans hn, ?_, ?_⟩
  · rw [logSize_evenLength _ _ htag]
    simpa only [one_mul] using overhead_le (d := 1) hp hk
  · exact (even_fits hh ht cap rfl (Nat.div_le_self (sampleBits h t) K)).trans hn

/-- The odd tag also records an address and the length of the suffix. -/
theorem odd_code {h t K c u z m : ℕ} (hh : 100 ≤ h) (ht : 1 ≤ t)
    (cap : t ≤ Nat.log 2 (Nat.log 2 h)) (hc : 0 < c) (hk : 100 * (c + 1) + 2 ≤ K)
    (hu : u ≤ 2 ^ (c * sampleBits h t)) (hz : z < 2 ^ (3 * (sampleBits h t + 1)))
    (hm : m ≤ 2 ^ (c * sampleBits h t)) :
    let b := sampleBits h t
    let B := codeBits c b
    let n := oddLength B h z m
    oddTag h z m < 2 ^ B ∧ h ≤ n ∧ logSize n ≤ K * b ∧
      oddArity u (fieldWidth c b) (2 ^ (c * b)) (depthCap h t / K) ≤ n := by
  dsimp only
  have hb : logSize h ≤ sampleBits h t :=
    (index_bits_le h t ht).trans (Nat.le_mul_of_pos_left _ ht)
  have hp : 0 < sampleBits h t := lt_of_lt_of_le (Nat.succ_pos (Nat.log 2 h)) hb
  have hi : h ≤ 2 ^ sampleBits h t :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two h).le.trans (Nat.pow_le_pow_right Nat.two_pos hb)
  have htag : oddTag h z m < 2 ^ codeBits c (sampleBits h t) := oddTag_lt hp hi hz hm
  have hB : sampleBits h t ≤ codeBits c (sampleBits h t) :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < 100 * (c + 1))
  have hn := pow_le_oddLength (codeBits c (sampleBits h t)) h z m
  refine ⟨htag, hi.trans ((Nat.pow_le_pow_right Nat.two_pos hB).trans hn), ?_, ?_⟩
  · rw [logSize_oddLength _ _ _ _ htag]
    exact overhead_le hp hk
  · exact (odd_fits hh ht cap rfl (Nat.div_le_self (depthCap h t) K) hu hc).trans hn

end Jet.Chain
