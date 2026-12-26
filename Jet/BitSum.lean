import Jet.Check

/-! # Binary field sums by coordinatewise parity -/

namespace Jet.Chain

open Cslib

/-- Summing field elements adds one parity circuit to each coordinate. -/
theorem Bits.sum {n w a : ℕ} {hw : w ≠ 0} {ι : Type} [Fintype ι]
    (f : ι → BitString n → BinaryField w) (hf : ∀ i, Bits hw (f i) a) :
    Bits hw (fun z ↦ ∑ i, f i z) (parityCost (Fintype.card ι) + a) := by
  intro j
  let e := (Fintype.equivFin ι).symm
  let x : BitString n → BitString (Fintype.card ι) :=
    fun z k ↦ BinaryField.equivBits hw (f (e k) z) j
  have eval : (fun z ↦ BinaryField.equivBits hw (∑ i, f i z) j) =
      (fun z ↦ parity (Fintype.card ι) (x z)) := by
    funext z
    rw [map_sum, Finset.sum_apply, parity, parityOn_eq_sum]
    exact (e.sum_comp (fun i ↦ BinaryField.equivBits hw (f i z) j)).symm
  have hp : Easy (parity (Fintype.card ι)) (parityCost (Fintype.card ι)) :=
    parity_circuit _
  rw [eval]
  exact hp.subst x (fun k ↦ hf (e k) j)

end Jet.Chain
