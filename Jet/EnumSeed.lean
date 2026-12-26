/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Adapted from CSLib Frontier, DepthPreservingBFNW/Internal/Estimator.lean.
-/

module

public import Jet.EvalSample
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Estimator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Enumerating all sample words for the suffix test

The seed length is calculated from the arity and output length. Cap this length by the
logarithm of the supplied padding so that arbitrary malformed inputs also have a time bound.
-/

namespace Jet.Chain

open Cslib Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal
open Turing Turing.MultiTapeTM ComputableInPolyTime

private abbrev EnumData := (ℕ × ℕ) × List Bool

private abbrev encEnumData : EnumData ↪ List Bool :=
  encProd (encProd encUnary encUnary) encBits

private def enumWith (S : ((ℕ × ℕ) × List Bool × List Bool) × ℕ → List Bool)
    (p : EnumData × ℕ) : List (List Bool) :=
  let ℓ := min (bfnwSeed p.1.1.1 p.1.1.2) (Nat.log 2 p.2)
  (BitString.enumList ℓ).map fun z ↦ S ((p.1.1, p.1.2, z), p.2)

private theorem poly_enumWith {S : ((ℕ × ℕ) × List Bool × List Bool) × ℕ → List Bool}
    (hS : ComputableInPolyTime S
      (encProd (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encUnary)
      encBits) :
    ComputableInPolyTime (enumWith S) (encProd encEnumData encUnary) (encList encBits) := by
  obtain ⟨_, _, _, _, _, _, hseed, _⟩ := computableInPolyTime_bfnwParams 1 1 le_rfl
  let e := encProd encEnumData encUnary
  have hdata := fst encEnumData encUnary
  have hpad := snd encEnumData encUnary
  have hℓ : ComputableInPolyTime (fun p : EnumData × ℕ ↦
      min (bfnwSeed p.1.1.1 p.1.1.2) (Nat.log 2 p.2)) e encUnary :=
    unary_min.comp ((hseed.comp hdata.fst').prod (unary_log_two.comp hpad))
  have hz := bitsEnumList_of_polyBounded hℓ (polyBounded_two_pow_min_log encEnumData _)
  have hp := fst e encBits
  have hargs := (hdata.fst'.comp hp).prod ((hdata.snd'.comp hp).prod (snd e encBits))
  exact mapWithInput
    (f := fun (p : EnumData × ℕ) (z : List Bool) ↦ S ((p.1.1, p.1.2, z), p.2))
    hz (hS.comp (hargs.prod (hpad.comp hp)))

public section

/-- One output per seed in little-endian index order, with repetitions preserved. -/
@[expose] noncomputable def sampleWords (k m : ℕ) (f : BooleanFunction k) : List (List Bool) :=
  (BitString.enum (bfnwSeed k m)).map fun z ↦ List.ofFn (sample k m f z)

theorem mem_sampleWords {k m : ℕ} {f : BooleanFunction k} {y : List Bool} :
    y ∈ sampleWords k m f ↔ ∃ z, List.ofFn (sample k m f z) = y := by
  simp only [sampleWords, List.mem_map, BitString.mem_enum, true_and]

theorem all_sampleWords (k m : ℕ) (f : BooleanFunction k) (test : List Bool → Bool) :
    (sampleWords k m f).all test = true ↔ ∀ z, test (List.ofFn (sample k m f z)) = true := by
  rw [List.all_eq_true]
  constructor
  · exact fun h z ↦ h _ (mem_sampleWords.mpr ⟨z, rfl⟩)
  · intro h y hy
    obtain ⟨z, rfl⟩ := mem_sampleWords.mp hy
    exact h z

/-- Uniform list construction given the full table and any sufficient padding. -/
theorem exists_enumSample_unary :
    ∃ E : ((ℕ × ℕ) × List Bool) × ℕ → List (List Bool),
      ComputableInPolyTime E (encProd (encProd (encProd encUnary encUnary) encBits) encUnary)
        (encList encBits) ∧
      ∀ (k m : ℕ) (f : BooleanFunction k) (pad : ℕ), 2 ^ bfnwSeed k m ≤ pad →
        E (((k, m), List.ofFn (fun i ↦ f ((BitString.equivFin k).symm i))), pad) =
          sampleWords k m f := by
  obtain ⟨S, hS, heq⟩ := exists_evalSample_unary
  refine ⟨enumWith S, poly_enumWith hS, ?_⟩
  intro k m f pad hpad
  have hℓ : bfnwSeed k m ≤ Nat.log 2 pad := by
    have h := Nat.log_mono_right (b := 2) hpad
    rwa [Nat.log_pow Nat.one_lt_two] at h
  unfold enumWith sampleWords
  dsimp only
  rw [Nat.min_eq_left hℓ, BitString.enumList_eq_map_ofFn, List.map_map]
  exact List.map_congr_left fun z _ ↦ heq k m f z pad hpad

/-- The input can be the very list accepted by the tester, interpreted in MCSP order. -/
theorem exists_enumSample_table :
    ∃ E : ((ℕ × ℕ) × List Bool) × ℕ → List (List Bool),
      ComputableInPolyTime E (encProd (encProd (encProd encUnary encUnary) encBits) encUnary)
        (encList encBits) ∧
      ∀ (k m : ℕ) (T : List Bool) (pad : ℕ), T.length = 2 ^ k → 2 ^ bfnwSeed k m ≤ pad →
        E (((k, m), T), pad) = sampleWords k m (tableFunction k T) := by
  obtain ⟨E, hE, heq⟩ := exists_enumSample_unary
  refine ⟨E, hE, ?_⟩
  intro k m T pad hT hpad
  have h := ofFn_truthTable_tableFunction hT
  exact (congrArg (fun t ↦ E (((k, m), t), pad)) h.symm).trans
    (heq k m (tableFunction k T) pad hpad)

/-- Lift a polynomial-time test carrying arbitrary shared input to the universal seed check. -/
theorem exists_checkSamples {α : Type} {e : α ↪ List Bool}
    {args : α → ((ℕ × ℕ) × List Bool) × ℕ} {test : α → List Bool → Bool}
    (ha : ComputableInPolyTime args e (encProd (encProd (encProd encUnary encUnary) encBits)
      encUnary))
    (ht : ComputableInPolyTime (fun p : α × List Bool ↦ test p.1 p.2)
      (encProd e encBits) encBool) :
    ∃ check : α → Bool, ComputableInPolyTime check e encBool ∧
      ∀ (a : α) (k m : ℕ) (T : List Bool) (pad : ℕ), args a = (((k, m), T), pad) →
        T.length = 2 ^ k → 2 ^ bfnwSeed k m ≤ pad →
        (check a = true ↔ ∀ z, test a (List.ofFn (sample k m (tableFunction k T) z)) = true) := by
  obtain ⟨E, hE, heq⟩ := exists_enumSample_table
  refine ⟨fun a ↦ (E (args a)).all (test a), allWithInput (test := test) (hE.comp ha) ht, ?_⟩
  intro a k m T pad h hT hpad
  simpa only [h, heq k m T pad hT hpad] using all_sampleWords k m (tableFunction k T) (test a)

end
end Jet.Chain
