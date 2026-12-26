/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Adapted from CSLib Frontier, DepthPreservingBFNW/Internal/Reconstruction.lean.
-/

module

public import Jet.ReconCost
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Params
public import CslibFrontier.Computability.Circuit.SatCount
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Reconstruction

/-! Exact De Morgan reconstruction from a predictor or a distinguishing circuit. -/

public section

namespace Jet

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal
open Cslib.Crypto.PRG.NisanWigderson

/-- A predictor for the amplified function suffices without the NW hybrid argument. -/
theorem even_recover {k m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction k)
    (C : Circuit Boolean.signature (bfnwNg k m) 1)
    (h : 1 / 2 + (1 / 12 : ℝ) / m ≤
      (#{x | C.eval Boolean.interpretation x 0 = bfnwHardFn k m f x} : ℝ) / 2 ^ bfnwNg k m) :
    ∃ Cf : Circuit Boolean.signature k 1,
      Cf.Computes Boolean.interpretation (single f) ∧ Cf.depth ≤ C.depth + reconCost k m := by
  obtain ⟨C₂, hd₂, _, herr₂⟩ := exists_bfnw_stage2_xor_hardcore dmBasis hm f C h
  obtain ⟨C₁, g, heval, hd₁, _, herr₁⟩ := exists_bfnw_stage3_hadamard dmBasis f C₂ herr₂
  obtain ⟨Cf, hf, hdf, _⟩ :=
    exists_bfnw_stage4_lagrange_majority dmBasis f C₁ g heval herr₁
  refine ⟨Cf, hf, ?_⟩
  change Cf.depth ≤ C.depth + dmBasis.reconDepthAdd k m
  dsimp only [BFNWBasis.reconDepthAdd]
  omega

/-- The deterministic NW sample using Frontier's greedy design and amplified function. -/
@[expose] noncomputable def sample (k m : ℕ) (f : BooleanFunction k) :
    BitString (bfnwSeed k m) → BitString m :=
  fun z ↦ generator (Design.greedy (bfnwSeed k m) (bfnwNg k m) (bfnwA m) m
    (bfnw_greedy_length_ge k m)) (bfnwHardFn k m f) z

/-- Distinguishing the sample from uniform with advantage above 1/12 recovers the slice. -/
theorem sample_recover {k m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction k)
    (C : Circuit Boolean.signature m 1)
    (hbreak : (1 : ℝ) / 12 <
      |(#{z : BitString (bfnwSeed k m) |
          C.eval Boolean.interpretation (sample k m f z) 0 = true} : ℝ) / 2 ^ bfnwSeed k m -
        (C.satCount Boolean.interpretation : ℝ) / 2 ^ m|) :
    ∃ Cf : Circuit Boolean.signature k 1,
      Cf.Computes Boolean.interpretation (single f) ∧ Cf.depth ≤ C.depth + reconCost k m := by
  obtain ⟨Cf, hf, hd, _⟩ := exists_bfnw_circuit_of_breaks_bfnw dmBasis hm f C hbreak
  exact ⟨Cf, hf, hd⟩

end Jet
