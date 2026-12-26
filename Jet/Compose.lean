import Jet.Trace
import CslibFrontier.Computability.Circuit.Pi

namespace Jet
open Cslib.Circuits Cslib.Circuits.Boolean

theorem TraceDepth.comp {n m k a b : ℕ} {D : Circuit signature m k} {C : Circuit signature n m}
    (hd : TraceDepth D a) (hc : TraceDepth C b) : TraceDepth (D.comp C) (a + b) := by
  have left (w : Wire n C.size) :
      Easy (fun z => (C.program.append C.outputs D.program).trace interpretation z
        (w.castAdd D.size)) (a + b) := by
    obtain ⟨W, bound, eval⟩ := hc w
    exact ⟨W, bound.trans (Nat.le_add_left b a), fun z =>
      (eval z).trans (Program.trace_append_castAdd C.program C.outputs interpretation z
        D.program w).symm⟩
  have right (w : Wire m D.size) :
      Easy (fun z => (C.program.append C.outputs D.program).trace interpretation z
        (Program.appendedWire C.outputs w)) (a + b) := by
    obtain ⟨W, bound, eval⟩ := hd w
    have outputs : ∀ i, ∃ U : Circuit signature n 1, U.depth ≤ b ∧
        ∀ z, U.eval interpretation z 0 = C.program.trace interpretation z (C.outputs i) :=
      fun i => hc (C.outputs i)
    choose U depth value using outputs
    refine ⟨W.comp (Circuit.pi U), (Circuit.depth_comp_le _ _).trans
      (Nat.add_le_add bound (Circuit.depth_pi_le U depth)), fun z => ?_⟩
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_pi, Program.trace_append_appendedWire]
    have feed : (fun i => (U i).eval interpretation z 0) =
        fun i => C.program.trace interpretation z (C.outputs i) := funext fun i => value i z
    rw [feed]
    exact eval _
  change ∀ w : Wire n (C.size + D.size),
    Easy (fun z => (C.program.append C.outputs D.program).trace interpretation z w) (a + b)
  intro w
  cases w with
  | input i => exact left (.input i)
  | gate j =>
    induction j using Fin.addCases with
    | left i => exact left (.gate i)
    | right i => exact right (.gate i)

end Jet
