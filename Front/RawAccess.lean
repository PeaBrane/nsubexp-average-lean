import Front.TableInput

/-! Recover the wire and operation numbers directly from the short code. -/
namespace Front
open Cslib.Circuits

variable {p g m : ℕ}

theorem serial_toNat (w : Wire p g) : (wireSerial w).val = w.toNat := by
  cases w with
  | input i => rfl
  | gate i =>
    simp [wireSerial, Wire.equiv, Wire.toNat, Nat.add_comm]

def rawGate (c : Raw) (i : ℕ) := c.1.getD i (.const false, [])

def rawArg (c : Raw) (i k : ℕ) := (rawGate c i).2.getD k 0

def rawOut (c : Raw) (i : ℕ) := c.2.getD i 0

variable (C : Circuit Boolean.signature p m)

theorem rawGate_code (i : Fin C.size) :
    rawGate C.code i.val = (C.program.lines i).code :=
  Program.getD_code C.program i _

theorem rawArg_code (i : Fin C.size) (k : Fin (Boolean.signature.Arity (C.program.lines i).op)) :
    rawArg C.code i.val k.val = (wireSerial ((C.program.lines i).wires k)).val := by
  rw [serial_toNat, rawArg, rawGate_code]
  simp [Line.code]

theorem rawOut_code (o : Fin m) : rawOut C.code o.val = (wireSerial (C.outputs o)).val := by
  rw [serial_toNat]
  simp [rawOut, Circuit.code]

end Front
