/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Params
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Foundations.Data.BitString.Basic
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Estimator
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Evaluating the BFNW amplification of an explicit table

Adapted from CSLib Frontier's `DepthPreservingBFNW.Internal.Estimator`. Read the true
grid points from the table in little-endian index order. Internally restrict enumeration
by a polynomial in the actual table length, so the time bound covers malformed inputs too.
-/

namespace Jet

open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal
open Turing Turing.MultiTapeTM ComputableInPolyTime

private abbrev AmpData := (ℕ × ℕ) × List Bool × List Bool

private abbrev encAmpData : AmpData ↪ List Bool :=
  encProd (encProd encUnary encNat) (encProd encBits encBits)

private def evalWithPad (p : AmpData × ℕ) : Bool :=
  let K := p.1.1.1
  let m := p.1.1.2
  let L := Nat.log 2 p.2
  let w := min (bfnwW K) L
  let b := min (bfnwB K) L
  let u := bfnwU K
  let pts := (BitString.enumList (min (u * b) L)).filter fun z ↦
    p.1.2.1.getD (ofBits (z.take K)) false
  evalBFNWCore (fieldTable w) w b u (bfnwT K m) (BitString.enumList b) pts p.1.2.2

private theorem poly_evalWithPad :
    ComputableInPolyTime evalWithPad (encProd encAmpData encUnary) encBool := by
  obtain ⟨_, hB, hU, hW, _, _, _, _⟩ := computableInPolyTime_bfnwParams 1 1 le_rfl
  have h2B : ComputableInPolyTime (fun K ↦ 2 ^ bfnwB K) encUnary encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hB)
      (unary_mul' (const 2) (unary_add' id' (const 3))) bfnwB_le_two_mul
  have hD : ComputableInPolyTime bfnwD encUnary encUnary :=
    unary_mul' hU (unary_sub' h2B (const 1))
  have hΔ : ComputableInPolyTime bfnwNDelta encUnary encUnary :=
    unary_mul' (unary_mul' (const 12) hW) (unary_add' hD (const 1))
  let encIn := encProd encAmpData encUnary
  have hdata := fst encAmpData encUnary
  have hK := hdata.fst'.fst'
  have hm := hdata.fst'.snd'
  have htab := hdata.snd'.fst'
  have ht := unary_mul' (hΔ.comp hK)
    (unary_add' (binary_log_two.comp (binary_mul' (const 24) hm)) (const 2))
  have hmin {f : AmpData × ℕ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
      ComputableInPolyTime (fun p ↦ min (f p) (Nat.log 2 p.2)) encIn encUnary :=
    unary_min.comp (hf.prod (unary_log_two.comp (snd encAmpData encUnary)))
  have hw := hmin (hW.comp hK)
  have hb := hmin (hB.comp hK)
  have hu := hU.comp hK
  have hub := hmin (unary_mul' hu hb)
  have hfield := computableInPolyTime_fieldTable hw (polyBounded_two_pow_min_log encAmpData _)
  have hnodes := bitsEnumList_of_polyBounded hb (polyBounded_two_pow_min_log encAmpData _)
  have hgrid := bitsEnumList_of_polyBounded hub (polyBounded_two_pow_min_log encAmpData _)
  have hpair := fst encIn encBits
  have hidx := bitsToNat.comp (bitsTakeWithInput (snd encIn encBits) (hK.comp hpair))
  have hpts := filterWithInput
    (test := fun (p : AmpData × ℕ) (z : List Bool) ↦
      p.1.2.1.getD (ofBits (z.take p.1.1.1)) false)
    hgrid (listGetD_binary (encA := encBool) false (htab.comp hpair) hidx)
  exact (computableInPolyTime_evalBFNWCore.comp
    (encBFNWCoreInput_mk_polyTime hfield hw hb hu ht hnodes hpts hdata.snd'.snd')).of_enc_eq
      fun _ ↦ rfl

private theorem evalWithPad_eq (K m : ℕ) (f : BooleanFunction K) (x : BitString (bfnwNg K m)) :
    evalWithPad (((K, m), List.ofFn (fun i ↦ f ((BitString.equivFin K).symm i)), List.ofFn x),
      2 ^ (8 * (K + 2))) = bfnwHardFn K m f x := by
  let g (z : List Bool) := (List.ofFn (fun i ↦ f ((BitString.equivFin K).symm i))).getD
    (ofBits z) false
  let L : Language Bool := {z | g z = true}
  have hslice : L.slice K = f := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change g (List.ofFn y) = true ↔ _
    unfold g
    rw [ofBits_ofFn, List.getD_ofFn_of_lt _ (BitString.equivFin K y).isLt false]
    simp only [Fin.eta, Equiv.symm_apply_apply]
  have hW := bfnwW_le K
  have hB := bfnwB_le_bfnwW K
  have hub : bfnwU K * bfnwB K ≤ 8 * (K + 2) := by
    rw [bfnwU, Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self K (bfnwB K)
    omega
  unfold evalWithPad
  dsimp only
  rw [Nat.log_pow Nat.one_lt_two, Nat.min_eq_left (by omega : bfnwW K ≤ 8 * (K + 2)),
    Nat.min_eq_left (by omega : bfnwB K ≤ 8 * (K + 2)), Nat.min_eq_left hub]
  have h := evalBFNWCore_ofFn_eq (L := L) (gL := g) (fun _ ↦ Iff.rfl) x
  rw [hslice] at h
  exact h

public section

/-- One polynomial-time evaluator for all explicit tables, with binary parameter `m`.
The input supplies only the two parameters, the truth table and the point. -/
theorem exists_evalAmp :
    ∃ A : (ℕ × ℕ) × List Bool × List Bool → Bool,
      ComputableInPolyTime A
        (encProd (encProd encUnary encNat) (encProd encBits encBits)) encBool ∧
      ∀ (K m : ℕ) (f : BooleanFunction K) (x : BitString (bfnwNg K m)),
        A ((K, m), List.ofFn (fun i ↦ f ((BitString.equivFin K).symm i)), List.ofFn x) =
          bfnwHardFn K m f x := by
  let pad (p : AmpData) := (4 * p.2.1.length) ^ 8
  have hpad : ComputableInPolyTime pad encAmpData encUnary := by
    have h := unary_mul' (const 4)
      (length_bits.comp (snd (encProd encUnary encNat) (encProd encBits encBits)).fst')
    have h2 := unary_mul' h h
    have h4 := unary_mul' h2 h2
    refine (unary_mul' h4 h4).of_enc_eq fun p ↦ ?_
    apply congrArg encUnary
    dsimp only [pad, Function.comp_apply]
    ring
  refine ⟨fun p ↦ evalWithPad (p, pad p), poly_evalWithPad.comp (id'.prod hpad), ?_⟩
  intro K m f x
  have hpow : (4 * 2 ^ K) ^ 8 = 2 ^ (8 * (K + 2)) := by
    rw [mul_comm 8, pow_mul 2 (K + 2) 8, pow_add, mul_comm (2 ^ K), show (2 : ℕ) ^ 2 = 4 by decide]
  simp only [pad, List.length_ofFn, hpow]
  exact evalWithPad_eq K m f x

/-- Version for callers already providing `m` in unary. -/
theorem exists_evalAmp_unary :
    ∃ A : (ℕ × ℕ) × List Bool × List Bool → Bool,
      ComputableInPolyTime A
        (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBool ∧
      ∀ (K m : ℕ) (f : BooleanFunction K) (x : BitString (bfnwNg K m)),
        A ((K, m), List.ofFn (fun i ↦ f ((BitString.equivFin K).symm i)), List.ofFn x) =
          bfnwHardFn K m f x := by
  obtain ⟨A, hA, heq⟩ := exists_evalAmp
  have hp := fst (encProd encUnary encUnary) (encProd encBits encBits)
  have hu := hp.fst'.prod (unary_to_binary.comp hp.snd')
  exact ⟨A, hA.comp (hu.prod (snd _ _)), heq⟩

end
end Jet
