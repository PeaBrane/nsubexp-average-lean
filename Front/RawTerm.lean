import Front.Atoms
import Front.RowSerial
import Front.RawAccess
import Mathlib.Tactic.FinCases

/-! The two atoms and coefficient, looked up from raw circuit fields. -/
namespace Front
open Cslib.Circuits

abbrev AtomCode := Bool × Bool × Bool × ℕ
abbrev TermCode := (Bool × Bool) × AtomCode × AtomCode

def aWire (w : ℕ) : AtomCode := (true, false, false, w)
def aCoord (x : ℕ) : AtomCode := (false, true, false, x)
def aFixed (b : Bool) : AtomCode := (false, false, b, 0)

def positiveTerm (v : AtomCode) : TermCode := ((true, false), v, aFixed true)
def negativeTerm (v : AtomCode) : TermCode := ((true, true), v, aFixed true)
def zeroTerm : TermCode := ((false, false), aFixed false, aFixed true)

def gateCode (out : ℕ) (op : Boolean.Op) (a : ℕ → ℕ) : Fin 4 → TermCode :=
  let y := positiveTerm (aWire out)
  match op with
  | .const b => ![y, negativeTerm (aFixed b), zeroTerm, zeroTerm]
  | .not => ![y, negativeTerm (aFixed true), positiveTerm (aWire (a 0)), zeroTerm]
  | .and => ![y, ((true, true), aWire (a 0), aWire (a 1)), zeroTerm, zeroTerm]
  | .or => ![y, negativeTerm (aWire (a 0)), negativeTerm (aWire (a 1)),
      ((true, false), aWire (a 0), aWire (a 1))]

def rowCode (p : ℕ) (c : Raw) (r : ℕ) : Fin 4 → TermCode :=
  if r < p then ![positiveTerm (aWire r), negativeTerm (aCoord r), zeroTerm, zeroTerm]
  else if r < p + c.1.length then gateCode r (rawGate c (r - p)).1 (rawArg c (r - p))
  else ![positiveTerm (aWire (rawOut c (r - (p + c.1.length)))), zeroTerm, zeroTerm, zeroTerm]

variable {p g m : ℕ}

def atomCode : Atom p g → AtomCode
  | .wire w => aWire (wireSerial w).val
  | .coord j => aCoord j.val
  | .fixed b => aFixed b

def termCode (t : Monomial p g) : TermCode :=
  ((decide (t.sign ≠ 0), decide (t.sign < 0)), atomCode t.left, atomCode t.right)

theorem gateCode_eq (w : Wire p g) (op : Boolean.Op)
    (a : Fin (Boolean.signature.Arity op) → Wire p g) (b : ℕ → ℕ)
    (ok : ∀ k : Fin (Boolean.signature.Arity op), b k.val = (wireSerial (a k)).val) (k : Fin 4) :
    gateCode (wireSerial w).val op b k = termCode (gateTerms w op a k) := by
  cases op with
  | const x => fin_cases k <;> rfl
  | not =>
    have e0 : b 0 = _ := ok 0
    fin_cases k <;> simp only [gateCode, e0] <;> rfl
  | and =>
    have e0 : b 0 = _ := ok 0
    have e1 : b 1 = _ := ok 1
    fin_cases k <;> simp only [gateCode, e0, e1] <;> rfl
  | or =>
    have e0 : b 0 = _ := ok 0
    have e1 : b 1 = _ := ok 1
    fin_cases k <;> simp only [gateCode, e0, e1] <;> rfl

theorem rowCode_eq (C : Circuit Boolean.signature p m) (r : RowIndex C) (k : Fin 4) :
    rowCode p C.code (rowSerial C r).val k = termCode (rowTerms C r k) := by
  have len : C.code.1.length = C.size := Program.length_code C.program
  rcases r with i | (j | o)
  · rw [rowSerial_input, rowCode, if_pos i.isLt]
    fin_cases k <;> rfl
  · rw [rowSerial_gate, rowCode, len, if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left, rawGate_code]
    exact gateCode_eq (.gate j) (C.program.lines j).op (C.program.lines j).wires
      (rawArg C.code j.val) (rawArg_code C j) k
  · rw [rowSerial_output, rowCode, len, if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left, rawOut_code C o]
    fin_cases k <;> rfl

end Front
