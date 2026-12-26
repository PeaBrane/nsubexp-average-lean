import Jet.Check
import Jet.Terminal
import Jet.BitOps
import Jet.BitSum
import Mathlib.Algebra.BigOperators.Fin

/-! Circuit depth for evaluating the selected-clause terminal at an arbitrary field point. -/

namespace Jet.Chain

open Cslib

/-- All clauses can be evaluated in parallel before one coordinatewise parity. -/
theorem terminal_local {w : ℕ} (hw : w ≠ 0) {V C : Type} [Fintype C]
    (A : C → Fin 3 → V × Bool) :
    LocalDepth hw (terminal A : Fn (V ⊕ C) (BinaryField w))
      (6 * bitsCost w + parityCost (Fintype.card C)) := by
  intro n a x hx
  let miss (j : C) (i : Fin 3) (y : BitString n) :=
    if (A j i).2 then 1 - x y (.inl (A j i).1) else x y (.inl (A j i).1)
  have hm (j : C) (i : Fin 3) : Bits hw (miss j i) (bitsCost w + a) :=
    Bits.unary (hx (.inl (A j i).1)) (fun t ↦ if (A j i).2 then 1 - t else t)
  let clause (j : C) (y : BitString n) := x y (.inr j) * ∏ i, miss j i y
  have hc (j : C) : Bits hw (clause j) (4 * bitsCost w + a) := by
    have h12 := Bits.binary (hm j 1) (hm j 2) (· * ·)
    have h0 := (hm j 0).mono (Nat.le_add_left (bitsCost w + a) (bitsCost w))
    have hprod := Bits.binary h0 h12 (· * ·)
    have hsel := (hx (.inr j)).mono
      (show a ≤ bitsCost w + (bitsCost w + (bitsCost w + a)) by omega)
    simp only [clause, Fin.prod_univ_three, mul_assoc]
    exact (Bits.binary hsel hprod (· * ·)).mono (by omega)
  change Bits hw (fun y ↦ 1 - ∑ j, clause j y)
    (6 * bitsCost w + parityCost (Fintype.card C) + a)
  exact (Bits.unary (Bits.sum clause hc) (fun t ↦ 1 - t)).mono (by omega)

end Jet.Chain
