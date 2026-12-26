/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Jet.Chain
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Combinatorial
import CslibFrontier.Foundations.Data.Code.SelfCorrection

/-! Adapted from CSLib Frontier's `exists_lagrange_directions` in BFNW Reconstruction.
We fix directions on the whole field domain, using only the degree bound on each line. -/

namespace Jet.Odd

open Finset Cslib Cslib.BitString Cslib.Code Cslib.Complexity.DepthPreservingBFNW.Internal

/-- One tuple of directions recovers the chosen output bit at every point. -/
theorem directions {u w d : ℕ} (hw : w ≠ 0)
    (P R : (Fin u → BinaryField w) → BinaryField w) (deg : Jet.Chain.Degree P d)
    (ν : Fin (d + 1) ↪ BinaryField w) (hν : ∀ i, ν i ≠ 0)
    (err : 6 * (d + 1) * #{x | R x ≠ P x} ≤ Fintype.card (Fin u → BinaryField w))
    (j : Fin w) :
    ∃ V : Fin (4 * (u * w) + 3) → (Fin u → BinaryField w), ∀ z : Fin u → BinaryField w,
      strictMajority (4 * (u * w) + 3) (fun i ↦
        BinaryField.equivBits hw (lagrangeDecode ν R z (V i)) j) =
          BinaryField.equivBits hw (P z) j := by
  classical
  have hsize : #(univ : Finset (Fin u → BinaryField w)) ≤ 2 ^ (u * w) := by
    apply le_of_eq
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, BinaryField.card hw, ← pow_mul,
      Nat.mul_comm w u]
  obtain ⟨V, hV⟩ := exists_forall_strictMajority_eq (univ : Finset (Fin u → BinaryField w))
    (fun z v ↦ BinaryField.equivBits hw (lagrangeDecode ν R z v) j)
    (fun z ↦ BinaryField.equivBits hw (P z) j) hsize fun z _ ↦ by
      have hline (v : Fin u → BinaryField w) : lagrangeDecode ν P z v = P z := by
        apply lagrangeDecode_eq_of_exists_natDegree_le
        obtain ⟨p, hp, heval⟩ := deg z v
        refine ⟨p, hp, fun t ↦ (heval t).trans (congrArg P ?_)⟩
        funext i
        change z i + v i * t = z i + t * v i
        rw [mul_comm]
      have hlag := card_lagrangeDecode_ne_le_of_forall_eq ν hν hline R
      have hsub : #{v | BinaryField.equivBits hw (lagrangeDecode ν R z v) j ≠
            BinaryField.equivBits hw (P z) j} ≤ #{v | lagrangeDecode ν R z v ≠ P z} :=
        card_le_card fun v hv ↦ by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          exact fun heq ↦ hv (by rw [heq])
      exact ((Nat.mul_le_mul_left 6 (hsub.trans hlag)).trans_eq
        (mul_assoc 6 (d + 1) _).symm).trans err
  exact ⟨V, fun z ↦ hV z (mem_univ z)⟩

end Jet.Odd
