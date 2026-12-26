import Blocks.Check

namespace Delay

open Complexity

/-- A polynomial-time pair predicate has a machine that accepts with a single raw bit.
The bound uses the unencoded lengths, and acceptance at any time is sound. -/
theorem raw_check {P : List Bool × List Bool → Prop} (hp : PDec enc P) :
    ∃ (V : TuringMachine) (d : ℕ), ∀ z w : List Bool,
      (P (z, w) → V.Outputs (encode (z, w)) [true] ((z.length + w.length + 2) ^ d)) ∧
      (∀ t, V.Outputs (encode (z, w)) [true] t → P (z, w)) := by
  classical
  have readPair : PTime (fun p : List Bool × List Bool ↦ enc (encode p)) (fun p ↦ p) :=
    PTime.of_encode PTree.self
  have check : PDec (fun p ↦ enc (encode p)) P := hp.pull id readPair
  obtain ⟨V, c, run⟩ := PTime.exists_machine (x := fun p : List Bool × List Bool ↦ encode p)
    (y := fun p ↦ [decide (P p)]) (.cons check .nil)
  let n (p : List Bool × List Bool) := p.1.length + p.2.length + 2
  have hn : PBound (fun p ↦ enc (n p)) n := PTime.pbound PTree.self
  obtain ⟨d, hd⟩ := (((PBound.const 4).mul hn).pow c).exists_le_pow
    (fun _ ↦ Nat.le_add_left ..)
  refine ⟨V, d, fun z w ↦ ?_⟩
  have size : (encode (z, w)).length + 2 ≤ 4 * n (z, w) := by
    change codeLength (z, w) + 2 ≤ 4 * (z.length + w.length + 2)
    rw [codeLength_eq]
    change (enc z).size + (enc w).size + 1 + 2 ≤ _
    have hz : (enc z).size ≤ 4 * z.length + 1 := Tree.size_ofBits_le z
    have hw : (enc w).size ≤ 4 * w.length + 1 := Tree.size_ofBits_le w
    omega
  have out := (run (z, w)).mono ((Nat.pow_le_pow_left size c).trans (hd (z, w)))
  constructor
  · intro h
    simpa [h, n] using out
  · intro t ht
    simpa using out.unique ht

end Delay
