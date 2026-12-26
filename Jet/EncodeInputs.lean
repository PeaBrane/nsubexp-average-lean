import Shared.Complexity.Computability.Rules
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-! Construct Frontier input words in the Shared computability calculus. -/

namespace Jet

open Complexity Cslib.Encoding

theorem ctime_pair {α β ι : Type} {e : ι → Tree}
    {E : α ↪ List Bool} {F : β ↪ List Bool} {x : ι → α} {y : ι → β}
    (hx : CTime e (fun a => E (x a))) (hy : CTime e (fun a => F (y a))) :
    CTime e (fun a => encProd E F (x a, y a)) := by
  have frame : PTime enc (fun p : List Bool × List Bool =>
      (p.1.flatMap (fun b => [true, b]) ++ [false]) ++ p.2) := by ptime
  exact frame.ctime.along (fun a => (E (x a), F (y a))) (CTree.node hx hy)

theorem ctime_unary {ι : Type} {e : ι → Tree} {x : ι → ℕ} (hx : CTime e x) :
    CTime e (fun a => Turing.MultiTapeTM.encUnary (x a)) := by
  have unary : PTime enc (fun n : ℕ => List.replicate n true) :=
    PTime.replicate PTime.self (.const true)
  exact unary.ctime.along x hx

theorem ctime_bits {ι : Type} {e : ι → Tree} {x : ι → List Bool} (hx : CTime e x) :
    CTime e (fun a => encBits (x a)) :=
  hx

end Jet
