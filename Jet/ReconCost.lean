module

public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Params

/-! Explicit depth overhead from CSLib Frontier's De Morgan reconstruction basis. -/

@[expose] public section

namespace Jet
open Cslib.Complexity.DepthPreservingBFNW.Internal

def majorityCost (n : ℕ) := 2 + 23 * Nat.clog 2 (n + 2)
def parityCost (n : ℕ) := 6 + 69 * Nat.clog 2 ((n + 1) ^ 2 + 1)

def reconCost (k m : ℕ) :=
  (69 * bfnwA m + 75 + 1) + (majorityCost (bfnwTHc k m) + 2) + 5 +
    parityCost ((bfnwD k + 1) * bfnwW k) + majorityCost (4 * k + 3)

end Jet
