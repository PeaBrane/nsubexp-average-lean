import Jet.WordTypes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Uniform unary parameters for the verifier. Only powers of two need padding. -/

namespace Jet.Chain

open Turing.MultiTapeTM ComputableInPolyTime

/-- Compute the power in binary and saturate the unary decoder at the supplied pad. -/
def clippedPow (n pad : ℕ) : ℕ := min pad (2 ^ n)

theorem clippedPow_le (n pad : ℕ) : clippedPow n pad ≤ pad := min_le_left _ _

theorem clippedPow_eq {n pad : ℕ} (hp : 2 ^ n ≤ pad) : clippedPow n pad = 2 ^ n :=
  Nat.min_eq_right hp

theorem clippedPow_div_eq (K : ℕ) {n pad : ℕ} (hp : 2 ^ n ≤ pad) :
    clippedPow (n / K) pad = 2 ^ (n / K) :=
  clippedPow_eq ((Nat.pow_le_pow_right Nat.two_pos (Nat.div_le_self n K)).trans hp)

variable {α : Type} {enc : α ↪ List Bool} {h t b n pad : α → ℕ}

theorem poly_log (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun i ↦ Nat.log 2 (n i)) enc encUnary :=
  unary_log_two.comp hn

theorem poly_div (K : ℕ) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun i ↦ n i / K) enc encUnary :=
  unary_div' hn (const K)

theorem poly_logSize (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun i ↦ logSize (h i)) enc encUnary :=
  unary_add' (poly_log hh) (const 1)

theorem poly_baseBits (hh : ComputableInPolyTime h enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun i ↦ baseBits (h i) (t i)) enc encUnary :=
  unary_mul' (unary_mul' (const 128) ht) (poly_logSize hh)

theorem poly_sampleBits (hh : ComputableInPolyTime h enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun i ↦ sampleBits (h i) (t i)) enc encUnary :=
  unary_mul' ht (poly_baseBits hh ht)

theorem poly_depthCap (hh : ComputableInPolyTime h enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun i ↦ depthCap (h i) (t i)) enc encUnary :=
  unary_mul' ht (poly_sampleBits hh ht)

theorem poly_fieldWidth (c : ℕ) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun i ↦ fieldWidth c (b i)) enc encUnary :=
  unary_add' (unary_mul' (const 2) (unary_mul' (const c) hb)) (const 4)

theorem poly_testerBits (W : Tester) (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun i ↦ W.bits (h i)) enc encUnary :=
  unary_add' hh (unary_mul' (const W.c) (poly_log (unary_add' hh (const 2))))

theorem poly_clippedPow (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) :
    ComputableInPolyTime (fun i ↦ clippedPow (n i) (pad i)) enc encUnary :=
  binary_min_unary' hp (binary_two_pow.comp hn)

theorem poly_clippedPow_mul (c : ℕ) (hb : ComputableInPolyTime b enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) :
    ComputableInPolyTime (fun i ↦ clippedPow (c * b i) (pad i)) enc encUnary :=
  poly_clippedPow (unary_mul' (const c) hb) hp

theorem poly_clippedPow_div (K : ℕ) (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) :
    ComputableInPolyTime (fun i ↦ clippedPow (n i / K) (pad i)) enc encUnary :=
  poly_clippedPow (poly_div K hn) hp

end Jet.Chain
