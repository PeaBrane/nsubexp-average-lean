import Jet.Trace

namespace Jet
open Cslib.Circuits Cslib.Circuits.Boolean

private theorem easyInput {n g d : ℕ} (P : Program signature n g) (i : Fin n) :
    Easy (fun z => P.trace interpretation z (.input i)) d := by
  refine ⟨Circuit.wiring signature (fun _ : Fin 1 => i), ?_, fun z => ?_⟩
  · rw [Circuit.depth_wiring]
    exact Nat.zero_le _
  · simp only [Circuit.eval_wiring, Program.trace_input, Function.comp_apply]

theorem TraceDepth.append {n m k a b : ℕ} {C : Circuit signature n m} {D : Circuit signature n k}
    (hc : TraceDepth C a) (hd : TraceDepth D b) : TraceDepth (C.append D) (max a b) := by
  have firstTrace (w : Wire n C.size) :
      Easy (fun z => (C.program.append Wire.input D.program).trace interpretation z
        (w.castAdd D.size)) (max a b) := by
    obtain ⟨W, depth, eval⟩ := hc w
    refine ⟨W, depth.trans (le_max_left _ _), fun z => ?_⟩
    dsimp only
    rw [Program.trace_append_castAdd]
    exact eval z
  have secondTrace (w : Wire n D.size) :
      Easy (fun z => (C.program.append Wire.input D.program).trace interpretation z
        (Program.appendedWire Wire.input w)) (max a b) := by
    obtain ⟨W, depth, eval⟩ := hd w
    refine ⟨W, depth.trans (le_max_right _ _), fun z => ?_⟩
    simpa only [Program.trace_append_appendedWire, Program.trace_input] using eval z
  change ∀ w : Wire n (C.size + D.size),
    Easy (fun z => (C.program.append Wire.input D.program).trace interpretation z w) (max a b)
  intro w
  cases w with
  | input i => exact firstTrace (.input i)
  | gate j =>
    induction j using Fin.addCases with
    | left i => exact firstTrace (.gate i)
    | right i => exact secondTrace (.gate i)

theorem TraceDepth.wiring {n m d : ℕ} (s : Fin m → Fin n) :
    TraceDepth (Circuit.wiring signature s) d := by
  intro w
  cases w with
  | input i => exact easyInput (Circuit.wiring signature s).program i
  | gate j => exact Fin.elim0 j

theorem TraceDepth.pi {n m d : ℕ} {cs : Fin m → Circuit signature n 1}
    (hc : ∀ i, TraceDepth (cs i) d) : TraceDepth (Circuit.pi cs) d := by
  induction m with
  | zero =>
    rw [Circuit.pi]
    exact TraceDepth.wiring _
  | succ m ih =>
    rw [Circuit.pi]
    have prev := ih (cs := fun i => cs i.castSucc) (fun i => hc i.castSucc)
    simpa only [max_self] using prev.append (hc (Fin.last m))

theorem TraceDepth.mapInputs {n m k d : ℕ} {C : Circuit signature n m}
    (hc : TraceDepth C d) (s : Fin n → Fin k) : TraceDepth (C.mapInputs s) d := by
  intro w
  cases w with
  | input i => exact easyInput (C.mapInputs s).program i
  | gate j =>
    obtain ⟨W, depth, eval⟩ := hc (.gate j)
    refine ⟨W.comp (Circuit.wiring signature s), (Circuit.depth_comp_le _ _).trans ?_, fun z => ?_⟩
    · simpa only [Circuit.depth_wiring, Nat.add_zero] using depth
    · -- Expose this gate as an output to reuse evaluation under input renaming.
      let G : Circuit signature n 1 := ⟨C.program, fun _ => .gate j⟩
      rw [Circuit.eval_comp, Circuit.eval_wiring]
      exact (eval (z ∘ s)).trans (congrFun (G.eval_mapInputs s interpretation z) 0).symm

end Jet
