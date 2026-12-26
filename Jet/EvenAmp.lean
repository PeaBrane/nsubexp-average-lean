/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

The parameter calculation adapts CSLib Frontier's DepthPreservingBFNW/Internal/Estimator.lean.
-/

import Jet.EvalAmp
import Jet.Tagged
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Polynomial-time evaluation of the padded even output from an explicit table. -/

namespace Jet.Chain
open Cslib Cslib.MCSP Cslib.Complexity.DepthPreservingBFNW.Internal
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem acceptsPadded_of_length {a : ℕ} {word : List Bool} (h : a ≤ word.length) :
    ∃ pad, ∃ x : BitString (a + pad), word = List.ofFn x := by
  refine ⟨word.length - a, ?_⟩
  rw [Nat.add_sub_of_le h]
  exact ⟨word.get, (List.ofFn_get word).symm⟩

/-- The active width is computed from the unary pair alone. -/
theorem poly_bfnwNg :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ bfnwNg p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have clog : ComputableInPolyTime (Nat.clog 2) encUnary encUnary :=
    binary_clog_two.comp unary_to_binary
  have hB : ComputableInPolyTime bfnwB encUnary encUnary :=
    clog.comp (unary_add' id' (const 3))
  have hU : ComputableInPolyTime bfnwU encUnary encUnary :=
    unary_add' (unary_div' id' hB) (const 1)
  have h2B : ComputableInPolyTime (fun k ↦ 2 ^ bfnwB k) encUnary encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hB)
      (unary_mul' (const 2) (unary_add' id' (const 3))) bfnwB_le_two_mul
  have hD : ComputableInPolyTime bfnwD encUnary encUnary :=
    unary_mul' hU (unary_sub' h2B (const 1))
  have hW : ComputableInPolyTime bfnwW encUnary encUnary :=
    clog.comp (unary_add' hD (const 2))
  have hN : ComputableInPolyTime bfnwN0 encUnary encUnary :=
    unary_add' (unary_mul' hU hW) hW
  have hΔ : ComputableInPolyTime bfnwNDelta encUnary encUnary :=
    unary_mul' (unary_mul' (const 12) hW) (unary_add' hD (const 1))
  have hk := fst encUnary encUnary
  have hm := snd encUnary encUnary
  have ht := unary_mul' (hΔ.comp hk)
    (unary_add' (unary_log_two.comp (unary_mul' (const 24) hm)) (const 2))
  exact unary_mul' ht (hN.comp hk)

/-- A single machine ignores the padding and evaluates the amplified table on its active prefix. -/
theorem even_amp :
    ∃ A : (ℕ × ℕ) × List Bool × List Bool → Bool,
      ComputableInPolyTime A (encProd (encProd encUnary encUnary) (encProd encBits encBits))
        encBool ∧
      ∀ {k e : ℕ} {T word : List Bool}, T.length = 2 ^ k → bfnwNg k (2 ^ e) ≤ word.length →
        (A ((k, 2 ^ e), T, word) = true ↔
          acceptsPadded (a := bfnwNg k (2 ^ e))
            (fun pad x ↦ amplified e pad (tableFunction k T) x = true) word) := by
  obtain ⟨E, poly, spec⟩ := exists_evalAmp_unary
  refine ⟨fun p ↦ E (p.1, p.2.1, p.2.2.take (bfnwNg p.1.1 p.1.2)), ?_, ?_⟩
  · have args := fst (encProd encUnary encUnary) (encProd encBits encBits)
    have data := snd (encProd encUnary encUnary) (encProd encBits encBits)
    have active := bitsTakeWithInput data.snd' (poly_bfnwNg.comp args)
    exact poly.comp (args.prod (data.fst'.prod active))
  intro k e T word len fits
  obtain ⟨pad, x, rfl⟩ := acceptsPadded_of_length fits
  let y : BitString (bfnwNg k (2 ^ e)) := fun i ↦ x (Fin.castAdd pad i)
  have prefixEq : (List.ofFn x).take (bfnwNg k (2 ^ e)) = List.ofFn y := by
    rw [List.ofFn_add]
    exact List.take_left' List.length_ofFn
  have output : E ((k, 2 ^ e), T, List.ofFn y) = amplified e pad (tableFunction k T) x :=
    (congrArg (fun t ↦ E ((k, 2 ^ e), t, List.ofFn y))
      (ofFn_truthTable_tableFunction len).symm).trans (spec k (2 ^ e) (tableFunction k T) y)
  change E ((k, 2 ^ e), T, (List.ofFn x).take (bfnwNg k (2 ^ e))) = true ↔ _
  rw [prefixEq, output, acceptsPadded_iff]

end Jet.Chain
