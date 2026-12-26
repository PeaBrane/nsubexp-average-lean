import Jet.Setup
import Jet.StageCost

/-! At the first depth failure, the preceding suffix gives a hard amplified output. -/

namespace Jet.Chain
open Cslib

theorem first_failure {V : Type} [DecidableEq V] {w u s d e : ℕ} {hw : w ≠ 0}
    {f : Fn V (BinaryField w)} {ops : List (Stage V)}
    (bounded : Bounded f s ops) (terminal : LocalDepth hw f d)
    (fail : ¬ Fits hw f ops ops.length d) (room : s + 2 ≤ 2 ^ w)
    (lo : 1000000 * e ≤ d)
    (budget : 1000000 * (logSize u + logSize w + logSize s + (bitsCost w + 1) + 1) ≤ d)
    (idx : Fin u ≃ V) :
    ∃ m < ops.length, Fits hw f ops m d ∧ ∀ pad,
      ∀ g : BooleanFunction (oddArity u w s e + pad), Easy g e →
        correlation (binaryPredictor (oddOutput hw idx s e pad (truth f ops m)))
          (binaryPredictor g) ≤ 1 / (2 : ℝ) ^ e := by
  classical
  have bad : ∃ j ≤ ops.length, ¬ LocalDepth hw (truth f ops j) d := by
    by_contra none
    apply fail
    intro j hj
    by_contra hn
    exact none ⟨j, hj, hn⟩
  have first := Nat.find_spec bad
  cases hj : Nat.find bad with
  | zero =>
    rw [hj, truth_zero] at first
    exact (first.2 terminal).elim
  | succ m =>
    rw [hj] at first
    have hm : m < ops.length := first.1
    refine ⟨m, hm, ?_, ?_⟩
    · intro i hi
      by_contra hn
      have lt : i < Nat.find bad := hj.symm ▸ Nat.lt_succ_of_le hi
      exact Nat.find_min bad lt ⟨hi.trans hm.le, hn⟩
    intro pad g easy
    apply le_of_not_gt
    intro gap
    have deg : Degree (truth f ops m) s := degree_drop bounded (ops.length - m)
    have shallow := Odd.reconstruct (e := e) (r := pad) (g := g) hw
      (pull idx (truth f ops m)) (pull_degree idx deg) room easy gap
    have nextEq : truth f ops (m + 1) = applyStage (stageAt ops m hm) (truth f ops m) := by
      funext x
      rw [truth_succ f ops hm]
      simp only [op, step, dif_pos hm, applyStage]
    apply first.2
    rw [nextEq]
    intro n a x hx
    have nextDepth := apply_local (local_of_shallow idx shallow) (stageAt ops m hm) x hx
    exact nextDepth.mono (Nat.add_le_add_right (odd_room lo budget) a)

end Jet.Chain
