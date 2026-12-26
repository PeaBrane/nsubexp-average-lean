import Front.Rows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Each row equation is a signed sum of four products of two atoms.
Zero terms make the layout independent of the gate kind. -/
namespace Front
open Cslib.Circuits

inductive Atom (p g : ℕ)
  | wire (w : Wire p g)
  | coord (j : Fin p)
  | fixed (b : Bool)

structure Monomial (p g : ℕ) where
  sign : ℤ
  left : Atom p g
  right : Atom p g

variable {p g m : ℕ}

def Atom.value (x : Fin p → Bool) (v : Wire p g → ℤ) : Atom p g → ℤ
  | .wire w => v w
  | .coord j => bitInt (x j)
  | .fixed b => bitInt b

def Monomial.value (x : Fin p → Bool) (v : Wire p g → ℤ) (t : Monomial p g) : ℤ :=
  t.sign * t.left.value x v * t.right.value x v

def signed (c : ℤ) (a : Atom p g) : Monomial p g := ⟨c, a, .fixed true⟩

def blank : Monomial p g := signed 0 (.fixed false)

def gateTerms (w : Wire p g) (op : Boolean.Op)
    (a : Fin (Boolean.signature.Arity op) → Wire p g) : Fin 4 → Monomial p g :=
  let out := signed 1 (.wire w)
  match op with
  | .const b => ![out, signed (-1) (.fixed b), blank, blank]
  | .not => ![out, signed (-1) (.fixed true), signed 1 (.wire (a 0)), blank]
  | .and => ![out, ⟨-1, .wire (a 0), .wire (a 1)⟩, blank, blank]
  | .or => ![out, signed (-1) (.wire (a 0)), signed (-1) (.wire (a 1)),
      ⟨1, .wire (a 0), .wire (a 1)⟩]

def rowTerms (C : Circuit Boolean.signature p m) : RowIndex C → Fin 4 → Monomial p C.size
  | .inl j => ![signed 1 (.wire (.input j)), signed (-1) (.coord j), blank, blank]
  | .inr (.inl j) => gateTerms (.gate j) (C.program.lines j).op (C.program.lines j).wires
  | .inr (.inr o) => ![signed 1 (.wire (C.outputs o)), blank, blank, blank]

theorem gateTerms_eq (x : Fin p → Bool) (v : Wire p g → ℤ) (w : Wire p g)
    (op : Boolean.Op) (a : Fin (Boolean.signature.Arity op) → Wire p g) :
    ∑ k, (gateTerms w op a k).value x v = v w - wireOp op (v ∘ a) := by
  cases op <;>
    simp [Fin.sum_univ_succ, gateTerms, Monomial.value, signed, blank, Atom.value, bitInt,
      wireOp] <;> (try split_ifs) <;> ring

theorem rowTerms_eq (C : Circuit Boolean.signature p m) (x : Fin p → Bool)
    (v : Wire p C.size → ℤ) (r : RowIndex C) :
    ∑ k, (rowTerms C r k).value x v = rowError C x v r := by
  rcases r with i | (j | o)
  · simp [rowTerms, rowError, Fin.sum_univ_succ, Monomial.value, signed, blank, Atom.value,
      bitInt] <;> split_ifs <;> ring
  · exact gateTerms_eq x v _ _ _
  · simp [rowTerms, rowError, Fin.sum_univ_succ, Monomial.value, signed, blank, Atom.value,
      bitInt]

end Front
