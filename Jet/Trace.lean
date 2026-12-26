import Front.Decoder
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Formula

namespace Jet
open Cslib.Circuits Cslib.Circuits.Boolean

def Easy {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ C : Circuit signature n 1, C.depth ≤ d ∧ ∀ z, C.eval interpretation z 0 = f z

def TraceDepth {n m : ℕ} (C : Circuit signature n m) (d : ℕ) : Prop :=
  ∀ w : Wire n C.size, Easy (fun z => C.program.trace interpretation z w) d

end Jet
