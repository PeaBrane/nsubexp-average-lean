/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Jet.ReconCost
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Combinatorial
public import Cslib.Computability.Circuit.Boolean.Basic
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Reconstruction
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adapted from CSLib Frontier's DepthPreservingBFNW/Internal/Reconstruction.lean,
stages 2 and 3, for arbitrary field-valued functions and degree parameters. -/

public section

namespace Jet.Odd

open Finset Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal

@[expose] public def delta (w d : ℕ) : ℕ := 12 * w * (d + 1)

@[expose] public def reps (w d m : ℕ) : ℕ := delta w d * (Nat.log 2 (24 * m) + 2)

@[expose] public def trials (w d m : ℕ) : ℕ := 3 * (24 * m) ^ 2 * delta w d ^ 2 + 1

@[expose] public noncomputable def g0 {u w : ℕ} (hw : w ≠ 0)
    (P : (Fin u → BinaryField w) → BinaryField w) : BooleanFunction (u * w + w) :=
  fun y ↦ BinaryField.equivBits hw
    (P ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
      fun i ↦ y (Fin.castAdd w i))) ⬝ᵥ fun j ↦ y (Fin.natAdd (u * w) j)

@[expose] public noncomputable def amp {u w : ℕ} (d m : ℕ) (hw : w ≠ 0)
    (P : (Fin u → BinaryField w) → BinaryField w) :
    BooleanFunction (reps w d m * (u * w + w)) := xorPower (g0 hw P) (reps w d m)

private theorem xorDecode {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {u w d m : ℕ} (hw : w ≠ 0) (hm : 1 ≤ m)
    (P : (Fin u → BinaryField w) → BinaryField w)
    (C₃ : Circuit σ (reps w d m * (u * w + w)) 1)
    (hC₃_ag : 1 / 2 + (1 / 12 : ℝ) / m ≤
      (#{x | C₃.eval I x 0 = amp d m hw P x} : ℝ) / 2 ^ (reps w d m * (u * w + w))) :
    ∃ C₂ : Circuit σ (u * w + w) 1,
      C₂.depth ≤ C₃.depth + (B.depStrictMaj (trials w d m) + 2) ∧
      (#{y : BitString (u * w + w) | C₂.eval I y 0 ≠ g0 hw P y} : ℝ) ≤
        (1 / (delta w d : ℝ)) * 2 ^ (u * w + w) := by
  classical
  have hNδ1 : 1 ≤ delta w d := by
    show 0 < 12 * w * (d + 1)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hw)) (Nat.succ_pos d)
  set δ : ℝ := 1 / (delta w d : ℝ)
  set ε : ℝ := 1 / (24 * (m : ℝ))
  have hT_cond : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * trials w d m := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hN0 : (delta w d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only [ε, δ, trials]
    push_cast
    field_simp
    nlinarith
  have hC₃_strict :
      (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ reps w d m) * 2 ^ (reps w d m * (u * w + w)) <
      (#{x : BitString (reps w d m * (u * w + w)) |
        C₃.eval I x 0 = xorPower (g0 hw P) (reps w d m) x} : ℝ) :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (reps w d m * (u * w + w)))).1 <|
      (bfnw_xor_gap_lt hNδ1 hm).trans_le
        ((show (1 / 2 : ℝ) + 1 / (12 * m) = 1 / 2 + (1 / 12) / m by ring) ▸ hC₃_ag)
  obtain ⟨j_hc, idx, fill, flip, hj_lt, hC₂_err⟩ :=
    exists_strictMajority_singleBlock_err_lt (g0 hw P) (fun x ↦ C₃.eval I x 0)
      (by positivity) (by positivity)
      ((div_le_iff₀ (by positivity)).2 (by cast_linarith [hm])) hT_cond hC₃_strict
  let singleBlockSub (l : Fin j_hc) :
      Fin (reps w d m * (u * w + w)) → Fin (u * w + w) ⊕ Bool := fun pos ↦
    let p := finProdFinEquiv.symm pos
    if p.1 = idx l then .inl p.2 else .inr (fill l p.1 p.2)
  let copyC₃ (l : Fin j_hc) : Circuit σ (u * w + w) 1 :=
    B.condNot (flip l) (C₃.comp (B.subCircuit (singleBlockSub l)))
  let C₂ : Circuit σ (u * w + w) 1 := (B.strictMaj j_hc).comp (Circuit.pi copyC₃)
  have hC₂_eval (y : BitString (u * w + w)) :
      C₂.eval I y 0 = strictMajority j_hc fun l ↦
        C₃.eval I (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) 0 ^^
          flip l := by
    rw [show C₂ = (B.strictMaj j_hc).comp (Circuit.pi copyC₃) from rfl, Circuit.eval_comp,
      B.eval_strictMaj]
    refine congrArg (strictMajority j_hc) (funext fun l ↦ ?_)
    have hsub : substitute (singleBlockSub l) y =
        BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y) := funext fun pos ↦ by
      rw [show BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y) pos =
          Function.update (fill l) (idx l) y (finProdFinEquiv.symm pos).1
            (finProdFinEquiv.symm pos).2 from BitString.blocksEquiv_symm_apply _ pos]
      simp only [substitute, singleBlockSub]
      split_ifs with hpi
      · simp only [Sum.elim_inl, hpi, Function.update_self]
      · simp only [Sum.elim_inr, id_eq, Function.update_of_ne hpi]
    simp only [Circuit.eval_pi, copyC₃, B.eval_condNot, Circuit.eval_comp, B.eval_subCircuit, hsub]
  have hcopy_dep (l : Fin j_hc) : (copyC₃ l).depth ≤ C₃.depth + 2 :=
    (B.depth_condNot_le _ _).trans <| Nat.add_le_add_right
      ((Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (B.depth_subCircuit_le _) _)) 1
  have hmaj_dep := (B.depth_strictMaj_le j_hc).trans (B.depStrictMaj_mono hj_lt.le)
  exact ⟨C₂, by circuit_bound [C₂], by simpa only [hC₂_eval] using hC₂_err.le⟩

private theorem maskDecode {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {u w d : ℕ} (hw : w ≠ 0)
    (P : (Fin u → BinaryField w) → BinaryField w) (C₂ : Circuit σ (u * w + w) 1)
    (hC₂_err : (#{y : BitString (u * w + w) | C₂.eval I y 0 ≠ g0 hw P y} : ℝ) ≤
      (1 / (delta w d : ℝ)) * 2 ^ (u * w + w)) :
    ∃ (C₁_circ : Circuit σ (u * w) w)
      (C₁_fn : (Fin u → BinaryField w) → BinaryField w),
      (∀ x j, C₁_circ.eval I
        (BitString.pointBits (BinaryField.equivBits hw).toEquiv x) j =
        BinaryField.equivBits hw (C₁_fn x) j) ∧
      C₁_circ.depth ≤ C₂.depth + 4 ∧
      6 * (d + 1) * #{x | C₁_fn x ≠ P x} ≤
        Fintype.card (Fin u → BinaryField w) := by
  classical
  set enc := (BinaryField.equivBits hw).toEquiv
  obtain ⟨s₀, hs₀⟩ :=
    exists_mask_card_hadamardDecode_ne_le hw P (fun y ↦ C₂.eval I y 0) hC₂_err
  let maskSub (s : BitString w) : Fin (u * w + w) → Fin (u * w) ⊕ Bool :=
    Fin.addCases Sum.inl (fun j ↦ Sum.inr (s j))
  let maskC (s : BitString w) : Circuit σ (u * w) 1 :=
    C₂.comp (B.subCircuit (maskSub s))
  let C₁_circ : Circuit σ (u * w) w :=
    Circuit.pi fun j : Fin w ↦ B.xor2.comp ((maskC s₀).append (maskC (flipBit j s₀)))
  let C₁_fn : (Fin u → BinaryField w) → BinaryField w := fun x ↦
    enc.symm fun j ↦
      C₂.eval I (Fin.append (BitString.pointBits enc x) s₀) 0 ^^
      C₂.eval I (Fin.append (BitString.pointBits enc x) (flipBit j s₀)) 0
  have hmaskSub_eval (s : BitString w) (x : BitString (u * w)) :
      substitute (maskSub s) x = Fin.append x s :=
    funext <| Fin.addCases
      (fun i ↦ by
        simp only [substitute, maskSub, Fin.addCases_left, Sum.elim_inl, Fin.append_left])
      (fun j ↦ by
        simp only [substitute, maskSub, Fin.addCases_right, Sum.elim_inr, id_eq, Fin.append_right])
  have hC₁_eval (x : Fin u → BinaryField w) (j : Fin w) :
      C₁_circ.eval I (BitString.pointBits enc x) j = enc (C₁_fn x) j := by
    simp only [C₁_circ, C₁_fn, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_append,
      B.eval_xor2, maskC, B.eval_subCircuit, hmaskSub_eval, Equiv.apply_symm_apply]
  have hmask_d (s : BitString w) : (maskC s).depth ≤ C₂.depth + 1 := by
    have := B.depth_subCircuit_le (maskSub s)
    circuit_bound [maskC]
  have hxor_d := B.depth_xor2_le
  have hC₁_err_nat : 6 * (d + 1) * #{x | C₁_fn x ≠ P x} ≤
      Fintype.card (Fin u → BinaryField w) := by
    have hcoef : 2 * (w : ℝ) * (1 / (delta w d : ℝ)) = 1 / (6 * ((d : ℝ) + 1)) := by
      have hwR : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hw
      have hdR : ((d : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [delta]
      push_cast
      field_simp
      ring
    rw [hcoef] at hs₀
    exact_mod_cast (by rwa [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at hs₀ :
      6 * ((d : ℝ) + 1) * (#{x | C₁_fn x ≠ P x} : ℝ) ≤
        (Fintype.card (Fin u → BinaryField w) : ℝ))
  exact ⟨C₁_circ, C₁_fn, hC₁_eval, by circuit_bound [C₁_circ], hC₁_err_nat⟩

/-- Recover all field-output bits with one fixed Hadamard mask, using the De Morgan basis. -/
theorem decode {u w d m : ℕ} (hw : w ≠ 0) (hm : 1 ≤ m)
    (P : (Fin u → BinaryField w) → BinaryField w)
    (C : Circuit Boolean.signature (reps w d m * (u * w + w)) 1)
    (h : 1 / 2 + (1 / 12 : ℝ) / m ≤
      (#{x | C.eval Boolean.interpretation x 0 = amp d m hw P x} : ℝ) /
        2 ^ (reps w d m * (u * w + w))) :
    ∃ (C₁ : Circuit Boolean.signature (u * w) w)
      (R : (Fin u → BinaryField w) → BinaryField w),
      (∀ x j, C₁.eval Boolean.interpretation
        (BitString.pointBits (BinaryField.equivBits hw).toEquiv x) j =
        BinaryField.equivBits hw (R x) j) ∧
      C₁.depth ≤ C.depth + (majorityCost (trials w d m) + 2) + 4 ∧
      6 * (d + 1) * #{x | R x ≠ P x} ≤ Fintype.card (Fin u → BinaryField w) := by
  obtain ⟨C₂, hd₂, he₂⟩ := xorDecode dmBasis (d := d) (m := m) hw hm P C h
  obtain ⟨C₁, R, hR, hd₁, he₁⟩ := maskDecode dmBasis (d := d) hw P C₂ he₂
  exact ⟨C₁, R, hR, hd₁.trans (Nat.add_le_add_right hd₂ 4), he₁⟩

end Jet.Odd
