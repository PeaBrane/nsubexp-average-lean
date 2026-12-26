import Front.GateShape

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Filter

def gateCells (d : ℕ) (v : ProductInput) :=
  gateLimit d v.1.1 v.1.2 * 2 ^ freeBits v.1.1

theorem gateDepth_bound (d : ℕ) :
    Narrow prodWidth (fun v => (v.1.1 + v.1.2 + 2) ^ d) := by
  refine ⟨d, fun v => Nat.pow_le_pow_left ?_ d⟩
  simp only [prodWidth, encHeader, Cslib.Encoding.length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  omega

theorem gateCells_bound (d : ℕ) : Bounded prodWidth prodVolume (gateCells d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_fits
  let F : ℕ → ℕ := fun p => 2 ^ coreBits p * 2 ^ freeBits p
  let c := (Finset.range N).sup F
  have vol : Bounded prodWidth prodVolume (fun v => 2 ^ shaved v.1.1) := by
    refine ⟨0, fun v => ?_⟩
    simp only [prodVolume, pow_zero, mul_one]
    omega
  have full : Bounded prodWidth prodVolume (fun v => F v.1.1) := by
    refine (vol.add ((Narrow.const prodWidth c).bounded prodVolume)).mono fun v => ?_
    by_cases big : N ≤ v.1.1
    · have eq : F v.1.1 = 2 ^ shaved v.1.1 := by
        simpa only [one_mul, sumCount, F] using outputCount_eq (hN _ big) 1
      exact eq.le.trans (Nat.le_add_right _ _)
    · have le : F v.1.1 ≤ c := Finset.le_sup (f := F) (Finset.mem_range.mpr (by omega))
      exact le.trans (Nat.le_add_left _ _)
  refine (full.mul (gateDepth_bound d)).mono fun v => ?_
  exact (Nat.mul_right_comm _ _ _).le

theorem gateWord_bound (d : ℕ) :
    Narrow prodWidth (fun v => (encNat (gateCells d v)).length) := by
  simpa only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using
    (gateCells_bound d).prod_size

theorem gateCells_ge (d : ℕ) (v : ProductInput) :
    gateLimit d v.1.1 v.1.2 ≤ gateCells d v := by
  have le := Nat.mul_le_mul_left (gateLimit d v.1.1 v.1.2)
    (show 1 ≤ 2 ^ freeBits v.1.1 from Nat.one_le_two_pow)
  rwa [Nat.mul_one] at le

end Front
