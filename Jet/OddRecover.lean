/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Adapted from stage 4 of CSLib Frontier's DepthPreservingBFNW/Internal/Reconstruction.lean
to arbitrary points, output bits and fixed directions.
-/

module

public import Jet.ReconCost
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Combinatorial
public import CslibFrontier.Foundations.Data.Code.SelfCorrection
import CslibFrontier.Computability.Circuit.Pi
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Reconstruction
import Mathlib.Algebra.BigOperators.Fin

/-! Exact bit recovery from fixed line decoders in the De Morgan basis. -/

public section

namespace Jet.Odd

open Finset Cslib Cslib.Code Cslib.Circuits
open Cslib.Complexity.DepthPreservingBFNW.Internal

private noncomputable def shift {u w : ℕ} (hw : w ≠ 0) (c : Fin u → BinaryField w) :
    Circuit Boolean.signature (u * w) (u * w) :=
  Circuit.pi fun pos ↦
    dmBasis.condNot (BitString.pointBits (BinaryField.equivBits hw).toEquiv c pos)
      (Circuit.wiring Boolean.signature fun _ ↦ pos)

private theorem eval_shift {u w : ℕ} (hw : w ≠ 0) (c z : Fin u → BinaryField w) :
    (shift hw c).eval Boolean.interpretation
      (BitString.pointBits (BinaryField.equivBits hw).toEquiv z) =
        BitString.pointBits (BinaryField.equivBits hw).toEquiv (z + c) := by
  funext pos
  simp only [shift, Circuit.eval_pi, dmBasis.eval_condNot, Circuit.eval_wiring, Function.comp_apply]
  exact congrFun (BitString.pointBits_add (BinaryField.equivBits hw) z c).symm pos

private theorem shift_depth {u w : ℕ} (hw : w ≠ 0) (c : Fin u → BinaryField w) :
    (shift hw c).depth ≤ 1 := by
  unfold shift
  refine Circuit.depth_pi_le _ fun pos ↦ ?_
  exact (dmBasis.depth_condNot_le _ _).trans (by rw [Circuit.depth_wiring])

/-- Compute one exact bit by applying parity to the active interpolation bits per direction
and taking strict majority across directions. -/
theorem recover {u w d : ℕ} (hw : w ≠ 0)
    (P R : (Fin u → BinaryField w) → BinaryField w)
    (C : Circuit Boolean.signature (u * w) w)
    (hC : ∀ x j, C.eval Boolean.interpretation
      (BitString.pointBits (BinaryField.equivBits hw).toEquiv x) j =
        BinaryField.equivBits hw (R x) j)
    (ν : Fin (d + 1) ↪ BinaryField w) (j : Fin w)
    (V : Fin (4 * (u * w) + 3) → (Fin u → BinaryField w))
    (hV : ∀ z : Fin u → BinaryField w,
      strictMajority (4 * (u * w) + 3)
        (fun i ↦ BinaryField.equivBits hw (lagrangeDecode ν R z (V i)) j) =
          BinaryField.equivBits hw (P z) j) :
    ∃ Cf : Circuit Boolean.signature (u * w) 1,
      (∀ z, Cf.eval Boolean.interpretation
        (BitString.pointBits (BinaryField.equivBits hw).toEquiv z) 0 =
          BinaryField.equivBits hw (P z) j) ∧
      Cf.depth ≤ C.depth + 1 + parityCost ((d + 1) * w) + majorityCost (4 * (u * w) + 3) := by
  classical
  let activeSet : Finset (Fin (d + 1) × Fin w) :=
    univ.filter fun p ↦
      BinaryField.equivBits hw (lagrangeWeight ν p.1 * BinaryField.basis hw p.2) j = true
  let pairs := activeSet.toList
  have hlen : pairs.length ≤ (d + 1) * w := by
    simpa only [pairs, Finset.length_toList, Fintype.card_prod, Fintype.card_fin] using
      card_le_univ activeSet
  let trial (i : Fin (4 * (u * w) + 3)) : Circuit Boolean.signature (u * w) 1 :=
    (dmBasis.parityCirc pairs.length).comp (Circuit.pi fun idx : Fin pairs.length ↦
      let p := pairs[idx.val]
      (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ p.2).comp
        (C.comp (shift hw (ν p.1 • V i))))
  have htrial (i : Fin (4 * (u * w) + 3)) (z : Fin u → BinaryField w) :
      (trial i).eval Boolean.interpretation
        (BitString.pointBits (BinaryField.equivBits hw).toEquiv z) 0 =
          BinaryField.equivBits hw (lagrangeDecode ν R z (V i)) j := by
    rw [lagrangeDecode, BinaryField.equivBits_sum_mul_eq_parityOn hw]
    dsimp only [trial]
    rw [Circuit.eval_comp, dmBasis.eval_parityCirc, parity, parityOn_eq_sum, parityOn_eq_sum]
    symm
    change ∑ p ∈ activeSet, _ = _
    rw [← Finset.toList_toFinset activeSet, List.sum_toFinset _ (Finset.nodup_toList activeSet),
      ← Fin.sum_univ_fun_getElem pairs]
    refine sum_congr rfl fun idx _ ↦ ?_
    simp only [Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      eval_shift]
    exact (hC _ _).symm
  have hpar : (dmBasis.parityCirc pairs.length).depth ≤ parityCost ((d + 1) * w) :=
    (dmBasis.depth_parityCirc_le pairs.length).trans (dmBasis.depParity_mono hlen)
  have hmaj : (dmBasis.strictMaj (4 * (u * w) + 3)).depth ≤ majorityCost (4 * (u * w) + 3) :=
    dmBasis.depth_strictMaj_le _
  refine ⟨(dmBasis.strictMaj (4 * (u * w) + 3)).comp (Circuit.pi trial), fun z ↦ ?_, ?_⟩
  · rw [Circuit.eval_comp, dmBasis.eval_strictMaj, Circuit.eval_pi]
    exact (congrArg (strictMajority _) (funext fun i ↦ htrial i z)).trans (hV z)
  refine (Circuit.depth_comp_le _ _).trans ((Nat.add_comm _ _).trans_le (Nat.add_le_add ?_ hmaj))
  refine Circuit.depth_pi_le _ fun i ↦ ?_
  dsimp only [trial]
  refine (Circuit.depth_comp_le _ _).trans ((Nat.add_comm _ _).trans_le (Nat.add_le_add ?_ hpar))
  refine Circuit.depth_pi_le _ fun idx ↦ ?_
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, zero_add]
  exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add le_rfl (shift_depth hw _))

end Jet.Odd
