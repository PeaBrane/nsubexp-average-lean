/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Adapted from CSLib Frontier, DepthPreservingBFNW/Internal/Estimator.lean.
-/

module

public import Jet.EvalAmp
public import Jet.Even
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Estimator
import all CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Constructing the NW sample from a truth table

The same explicit table is used for every mask. Unary padding pays for greedy mask enumeration.
The output is the full sample in increasing coordinate order.
-/

namespace Jet

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal
open Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM ComputableInPolyTime

private abbrev SampleData := (ℕ × ℕ) × List Bool × List Bool

private abbrev encSampleData : SampleData ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd encBits encBits)

private def evalSampleWith (A : SampleData → Bool) (p : SampleData × ℕ) : List Bool :=
  let k := p.1.1.1
  let m := p.1.1.2
  let ℓ := min (bfnwSeed k m) (Nat.log 2 p.2)
  let n := bfnwNg k m
  let masks := (greedyMasks ℓ n (bfnwA m)).take m
  listGenerator (fun w ↦ A (p.1.1, p.1.2.1, w)) n masks p.1.2.2

private theorem poly_evalSampleWith {A : SampleData → Bool}
    (hA : ComputableInPolyTime A encSampleData encBool) :
    ComputableInPolyTime (evalSampleWith A) (encProd encSampleData encUnary) encBits := by
  obtain ⟨_, _, hu, hw, ht, ha, hseed, _⟩ := computableInPolyTime_bfnwParams 1 1 le_rfl
  let e := encProd encSampleData encUnary
  have hdata := fst encSampleData encUnary
  have hkm := hdata.fst'
  have hk := hkm.fst'
  have hm := hkm.snd'
  have hℓ : ComputableInPolyTime (fun p : SampleData × ℕ ↦
      min (bfnwSeed p.1.1.1 p.1.1.2) (Nat.log 2 p.2)) e encUnary :=
    unary_min.comp ((hseed.comp hkm).prod (unary_log_two.comp (snd encSampleData encUnary)))
  have hng : ComputableInPolyTime (fun p : SampleData × ℕ ↦ bfnwNg p.1.1.1 p.1.1.2)
      e encUnary :=
    unary_mul' (ht.comp hkm)
      (unary_add' (unary_mul' (hu.comp hk) (hw.comp hk)) (hw.comp hk))
  have hmasks := listTakeWithInput
    (computableInPolyTime_greedyMasks hℓ hng (ha.comp hm)
      (polyBounded_two_pow_min_log encSampleData _)) hm
  have hp := fst e encBits
  have hword := computableInPolyTime_restrictMask.comp
    ((snd e encBits).prod (hdata.snd'.snd'.comp hp))
  have harg := bitsTakeWithInput hword (hng.comp hp)
  have hbit := hA.comp ((hkm.comp hp).prod ((hdata.snd'.fst'.comp hp).prod harg))
  exact mapToBitsWithInput
    (f := fun (p : SampleData × ℕ) (mask : List Bool) ↦
      A (p.1.1, p.1.2.1, (restrictMask mask p.1.2.2).take (bfnwNg p.1.1.1 p.1.1.2)))
    hmasks hbit

private theorem sample_output_le (k m : ℕ) : m ≤ 2 ^ bfnwSeed k m := by
  refine (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le.trans
    (Nat.pow_le_pow_right Nat.two_pos ?_)
  have hlog : Nat.log 2 m ≤ Nat.log 2 (24 * m) := Nat.log_mono_right (by omega)
  have ht : Nat.log 2 (24 * m) + 2 ≤ bfnwT k m :=
    Nat.le_mul_of_pos_left _ (bfnwNDelta_pos k)
  have h0 : 0 < bfnwN0 k := by
    have := bfnwW_ge_two k
    unfold bfnwN0
    omega
  have hng : bfnwT k m ≤ bfnwNg k m := Nat.le_mul_of_pos_right _ h0
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (bfnwNg k m)
  unfold bfnwSeed
  omega

public section

/-- On every sufficient padding length, one polynomial-time machine generates the complete
sample for every explicit table and seed. Both numerical parameters are in unary. -/
theorem exists_evalSample_unary :
    ∃ S : ((ℕ × ℕ) × List Bool × List Bool) × ℕ → List Bool,
      ComputableInPolyTime S
        (encProd (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encUnary) encBits ∧
      ∀ (k m : ℕ) (f : BooleanFunction k) (z : BitString (bfnwSeed k m)) (pad : ℕ),
        2 ^ bfnwSeed k m ≤ pad →
        S (((k, m), List.ofFn (fun i ↦ f ((BitString.equivFin k).symm i)), List.ofFn z), pad) =
          List.ofFn (sample k m f z) := by
  obtain ⟨A, hA, heq⟩ := exists_evalAmp_unary
  refine ⟨evalSampleWith A, poly_evalSampleWith hA, ?_⟩
  intro k m f z pad hpad
  have hℓ : bfnwSeed k m ≤ Nat.log 2 pad := by
    have h := Nat.log_mono_right (b := 2) hpad
    rwa [Nat.log_pow Nat.one_lt_two] at h
  unfold evalSampleWith
  dsimp only
  rw [Nat.min_eq_left hℓ, listGenerator_take_greedyMasks (bfnw_greedy_length_ge k m)]
  have hfun : (fun w : BitString (bfnwNg k m) ↦
      A ((k, m), List.ofFn (fun i ↦ f ((BitString.equivFin k).symm i)), List.ofFn w)) =
      bfnwHardFn k m f := funext (heq k m f)
  rw [hfun] <;> rfl

/-- With binary output length, clamp it at the unary padding length on invalid inputs. -/
theorem exists_evalSample :
    ∃ S : ((ℕ × ℕ) × List Bool × List Bool) × ℕ → List Bool,
      ComputableInPolyTime S
        (encProd (encProd (encProd encUnary encNat) (encProd encBits encBits)) encUnary) encBits ∧
      ∀ (k m : ℕ) (f : BooleanFunction k) (z : BitString (bfnwSeed k m)) (pad : ℕ),
        2 ^ bfnwSeed k m ≤ pad →
        S (((k, m), List.ofFn (fun i ↦ f ((BitString.equivFin k).symm i)), List.ofFn z), pad) =
          List.ofFn (sample k m f z) := by
  obtain ⟨S, hS, heq⟩ := exists_evalSample_unary
  let enc := encProd (encProd encUnary encNat) (encProd encBits encBits)
  have hp := fst enc encUnary
  have hpad := snd enc encUnary
  have hm := binary_min_unary' hpad hp.fst'.snd'
  have hclamp := ((hp.fst'.fst'.prod hm).prod hp.snd').prod hpad
  refine ⟨fun p ↦ S (((p.1.1.1, min p.2 p.1.1.2), p.1.2), p.2), hS.comp hclamp, ?_⟩
  intro k m f z pad h
  simp only [Nat.min_eq_right ((sample_output_le k m).trans h)]
  exact heq k m f z pad h

end
end Jet
