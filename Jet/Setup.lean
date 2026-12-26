import Jet.Branches
import Jet.LogCost
import Jet.Qualitative

/-! Numerical requirements common to all addresses of the same table. -/
namespace Jet.Chain

def spread (W : Tester) (c : ℕ) := 10000000000 * (c + W.c + 2)

def GoodScale (W : Tester) (h b d D w s : ℕ) : Prop :=
  8 * s ^ 2 ≤ 2^w ∧ s + 2 ≤ 2^w ∧
  (∀ m ≤ s, 6 * bitsCost w + parityCost m ≤ d) ∧
  (∀ m ≤ s, SmallTest W h w s m d D) ∧
  (∀ u ≤ s, 1000000 * (logSize u + logSize w + logSize s + (bitsCost w + 1) + 1) ≤ d) ∧
  30000000 ≤ b

end Jet.Chain
