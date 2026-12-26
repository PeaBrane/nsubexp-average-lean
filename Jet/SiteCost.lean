import Jet.Interpolate
import Jet.StageCost
import Jet.BitSum

/-! Depth of a line evaluation. Each summand uses one proposed value and
one fresh field element, even when the latter is part of the input. -/

namespace Jet.Chain
open Cslib
variable {w s n d : ℕ} {V : Type} [DecidableEq V] {hw : w ≠ 0}

theorem site_bits (sites : Fin (s+1) ↪ BinaryField w) (ops : List (Stage V))
    (claim : ℕ → Fn V (BinaryField w)) {j : ℕ} (low : LocalDepth hw (claim j) d)
    (x : BitString n → Point V (BinaryField w)) (y : BitString n → BinaryField w)
    (hx : ∀ i, Bits hw (fun z => x z i) 1) (hy : Bits hw y 1) :
    Bits hw (fun z => (atSites sites ops claim j (x z)).eval (y z))
      (parityCost (s+1) + (bitsCost w + (d+1))) := by
  let term := fun (i : Fin (s+1)) (z : BitString n) =>
    claim j (step ops j (x z) (sites i)) *
      (Lagrange.basis Finset.univ sites i).eval (y z)
  have each (i) : Bits hw (term i) (bitsCost w + (d+1)) := by
    have val := low (fun z => step ops j (x z) (sites i))
      (step_bits ops j hx (Bits.constant hw n (sites i)))
    exact val.binary (hy.mono (by omega))
      (fun t u => t * (Lagrange.basis Finset.univ sites i).eval u)
  simpa only [term, Fintype.card_fin, atSites_eval] using Bits.sum term each

end Jet.Chain
