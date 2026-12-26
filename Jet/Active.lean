import Jet.Setup

/-! The active inputs of both amplified functions fit in the coded lengths. -/

namespace Jet.Chain

open Cslib.Complexity.DepthPreservingBFNW.Internal

private theorem mul_fits {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem scale_fits {h t b : ℕ} (hh : 100 ≤ h) (ht : 1 ≤ t)
    (cap : t ≤ Nat.log 2 (Nat.log 2 h)) (hb : b = sampleBits h t) :
    4 ≤ logSize h ∧ t ≤ logSize h ∧ 128 * logSize h ≤ baseBits h t ∧ logSize h ≤ b := by
  have hl := Nat.log_mono_right (b := 2) (by omega : 2 ^ 3 ≤ h)
  rw [Nat.log_pow Nat.one_lt_two] at hl
  have hcap := cap.trans (Nat.log_le_self 2 _)
  have hbase : 128 * logSize h ≤ baseBits h t :=
    Nat.mul_le_mul_right _ (by omega : 128 ≤ 128 * t)
  have hsample : baseBits h t ≤ b := by
    rw [hb, sampleBits]
    exact Nat.le_mul_of_pos_left _ ht
  refine ⟨?_, ?_, hbase, ?_⟩
  · unfold logSize
    omega
  · unfold logSize
    omega
  · omega

/-- The diagonal table's amplified input fits even at the shorter scale. -/
theorem even_fits {h t b e : ℕ} (hh : 100 ≤ h) (ht : 1 ≤ t)
    (cap : t ≤ Nat.log 2 (Nat.log 2 h)) (hb : b = sampleBits h t) (he : e ≤ b) :
    bfnwNg (3 * (b + 1)) (2 ^ e) ≤ 2 ^ baseBits h t := by
  obtain ⟨hl, htl, hbase, _⟩ := scale_fits hh ht cap hb
  have hlog : logSize h ≤ 2 ^ logSize h := Nat.lt_two_pow_self.le
  have htp := htl.trans hlog
  let r := logSize h + (7 + logSize h + logSize h)
  have hbp : b ≤ 2 ^ r := by
    rw [hb, sampleBits, baseBits]
    exact mul_fits htp (mul_fits (mul_fits (by decide : 128 ≤ 2 ^ 7) htp) hlog)
  have hboth : 3 * b + 11 ≤ 2 ^ (4 + r) := by
    rw [pow_add]
    have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    change 3 * b + 11 ≤ 16 * 2 ^ r
    omega
  have hk : 3 * (b + 1) + 3 ≤ 2 ^ (4 + r) := by omega
  have hm : logSize (2 ^ e) + 10 ≤ 2 ^ (4 + r) := by
    rw [logSize, Nat.log_pow Nat.one_lt_two]
    omega
  have hk20 : (3 * (b + 1) + 3) ^ 20 ≤ 2 ^ ((4 + r) * 20) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hk 20
  refine (bfnwNg_le _ _).trans ((mul_fits hk20 hm).trans (Nat.pow_le_pow_right Nat.two_pos ?_))
  dsimp only [r]
  omega

/-- The low-degree suffix's amplified input fits at the longer scale. -/
theorem odd_fits {h t b e c u : ℕ} (hh : 100 ≤ h) (ht : 1 ≤ t)
    (cap : t ≤ Nat.log 2 (Nat.log 2 h)) (hb : b = sampleBits h t) (he : e ≤ depthCap h t)
    (hu : u ≤ 2 ^ (c * b)) (hc : 0 < c) :
    oddArity u (2 * (c * b) + 4) (2 ^ (c * b)) e ≤ 2 ^ (100 * (c + 1) * b) := by
  obtain ⟨hl, htl, _, hlb⟩ := scale_fits hh ht cap hb
  let x := c * b
  have hbx : b ≤ x := Nat.le_mul_of_pos_left _ hc
  have hbp : b ≤ 2 ^ x := hbx.trans Nat.lt_two_pow_self.le
  have hep : e ≤ 2 ^ (x + x) := by
    rw [depthCap, ← hb] at he
    exact he.trans (mul_fits (htl.trans (hlb.trans hbp)) hbp)
  have hlog := Nat.log_mono_right (b := 2)
    (mul_fits (by decide : 24 ≤ 2 ^ 5) (le_refl ((2 : ℕ) ^ e)))
  rw [Nat.log_pow Nat.one_lt_two] at hlog
  have hfactor : Nat.log 2 (24 * 2 ^ e) + 2 ≤ 2 ^ (3 + (x + x)) := by
    rw [pow_add]
    have hp : 1 ≤ 2 ^ (x + x) := Nat.one_le_two_pow
    change Nat.log 2 (24 * 2 ^ e) + 2 ≤ 8 * 2 ^ (x + x)
    omega
  have hs : 2 ^ x + 1 ≤ 2 ^ (x + 1) := by
    rw [pow_succ]
    have hp : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    omega
  have hw : 2 * x + 4 ≤ 2 ^ (2 * x + 4) := Nat.lt_two_pow_self.le
  have hd := mul_fits (mul_fits (by decide : 12 ≤ 2 ^ 4) hw) hs
  have hu' : u + 1 ≤ 2 ^ (x + 1) := (Nat.add_le_add_right hu 1).trans hs
  have hblock : u * (2 * x + 4) + (2 * x + 4) ≤ 2 ^ ((x + 1) + (2 * x + 4)) := by
    rw [← Nat.succ_mul]
    exact mul_fits hu' hw
  refine (mul_fits (mul_fits hd hfactor) hblock).trans (Nat.pow_le_pow_right Nat.two_pos ?_)
  rw [mul_assoc 100, add_mul c 1, one_mul]
  dsimp only [x]
  omega

end Jet.Chain
