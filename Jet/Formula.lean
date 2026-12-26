import Jet.Trace
import Jet.Compose
import Jet.Closure
import CslibFrontier.Computability.Circuit.Unfolding

/-! # Witness circuits and the bad-clause checker with shallow wire functions -/

namespace Jet

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Every gate of the compiled circuit computes a subformula of the original formula. -/
theorem trace_formula {n d : ℕ} {F : Formula signature n} (h : F.depth ≤ d) :
    TraceDepth F.toCircuit d := by
  intro w
  refine ⟨(F.toCircuit.program.wireFormula w).toCircuit, ?_, fun z ↦ ?_⟩
  · refine (Formula.depth_toCircuit_le _).trans ?_
    cases w with
    | input i => exact Nat.zero_le _
    | gate k =>
      rw [Program.wireFormula_gate]
      refine Formula.gateFormula_toCircuit_of_closed
        (fun G : Formula signature n ↦ G.depth ≤ d) ?_ h k
      intro op args j hnode
      have sub := Finset.le_sup (f := fun i ↦ (args i).depth) (Finset.mem_univ j)
      exact sub.trans ((Nat.le_succ _).trans hnode)
  · rw [Formula.eval_toCircuit, Program.eval_wireFormula]

/-- Unfold only the designated output. Recompiling removes any deep unused gates. -/
theorem trace_witness {n d : ℕ} {f : (Fin n → Bool) → Bool} (h : Easy f d) :
    ∃ W : Circuit signature n 1, W.size ≤ 2 ^ d ∧ TraceDepth W d ∧
      ∀ z, W.eval interpretation z 0 = f z := by
  obtain ⟨C, depth, eval⟩ := h
  have hd := (C.depth_toFormula_le 0).trans depth
  refine ⟨(C.toFormula 0).toCircuit, ?_, trace_formula hd, fun z ↦ ?_⟩
  · rw [Formula.size_toCircuit]
    have fan := Formula.fanInAtMost_of_arity_le Boolean.arity_le_two (C.toFormula 0)
    exact (Formula.size_lt_pow_depth fan le_rfl).le.trans (Nat.pow_le_pow_right two_pos hd)
  · rw [Formula.eval_toCircuit, Circuit.eval_toFormula, eval]

/-- Run three witness queries in parallel after decoding, then apply the fixed violation test. -/
theorem trace_checker (S : Front.Source) (x : List Bool) (W : Circuit signature (S.r x) 1)
    {d : ℕ} (hd : TraceDepth (S.D x) d) (hw : TraceDepth W d) :
    TraceDepth (S.checker x W) (2 * d + 17) := by
  have test : TraceDepth SuccinctVerifier.violationTest.toCircuit 17 := by
    apply trace_formula
    simp only [SuccinctVerifier.violationTest, Formula.xor, Formula.depth_and,
      Formula.depth_or, Formula.depth_not, Formula.depth_input]
    decide
  unfold Front.Source.checker SuccinctVerifier.badClause
  rw [show 2 * d + 17 = 17 + max (d + 0) d + d by omega]
  refine TraceDepth.mapInputs (TraceDepth.comp (TraceDepth.comp test ?_) hd) _
  refine TraceDepth.append (TraceDepth.pi (d := d + 0) ?_) (TraceDepth.wiring (d := d) _)
  intro j
  exact TraceDepth.comp hw (TraceDepth.wiring (d := 0) _)

end Jet
