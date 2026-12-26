import Blocks.Delay
import Shared.Complexity.Machines.Time
import Shared.Complexity.Machines.SlowGrowth

namespace Delay

open Complexity

def checkWord (M A : TuringMachine) (a c : ℕ) (z w : List Bool) : Prop :=
  ∃ m < z.length, z = pack (z.take m) z.length ∧ guard M z.length m ∧
    ∃ q < w.length + 1, 2 ^ (m ^ a) = q ∧
      ∃ l < w.length + 1, l ≤ c*q+c ∧
        A.Outputs (encode (z.take m, w.take l)) [true] (c*q+c)

def recognizes (A : TuringMachine) (a c : ℕ) (H : Lang) : Prop :=
  ∀ x, x ∈ H ↔ ∃ u : List Bool, u.length ≤ c * 2 ^ (x.length ^ a) + c ∧
    A.Outputs (encode (x, u)) [true] (c * 2 ^ (x.length ^ a) + c)

end Delay
