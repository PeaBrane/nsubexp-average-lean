import Front.Sim
import Blocks.DecideH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool

namespace Jet

open Complexity

/-- Decide a Frontier Boolean test on inputs whose bit encodings are computable.
The simulation clock is polynomial in the encoded length, with no bound on
the work required to produce the input. -/
theorem cdec_of_boolean {α ι : Type} {E : α ↪ List Bool} {f : α → Bool}
    {e : ι → Tree} {x : ι → α}
    (poly : Turing.MultiTapeTM.ComputableInPolyTime f E Cslib.Encoding.encBool)
    (input : CTime e (fun a => E (x a))) : CDec e (fun a => f (x a) = true) := by
  obtain ⟨c, d, h⟩ := Turing.MultiTapeTM.computableInPolyTime_exists_timeAndSpace poly
  obtain ⟨M, run⟩ := Front.shared_outputs h
  have clock : PTime enc (fun z : List Bool => c * (z.length + 1) ^ d) :=
    (PTime.const c).mulNat ((PTime.self (α := List Bool)).length.succ.powConst d)
  have test : PDec enc (fun z : List Bool => M.Outputs z [true] (c * (z.length + 1) ^ d)) :=
    M.pdec_outputs PTime.self (.const [true]) clock
  refine (test.cdec.along (fun a => E (x a)) input).congr fun a => ?_
  have out := run (x a)
  rw [Cslib.Encoding.encBool_apply] at out
  constructor
  · intro yes
    rw [yes] at out
    exact out
  · intro accept
    exact (List.cons.inj (out.unique accept)).1

end Jet
