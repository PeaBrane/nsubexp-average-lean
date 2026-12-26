import Front.WireSerial

namespace Front

open Cslib.Circuits

variable {p m : ℕ} (C : Circuit Boolean.signature p m)

@[simp] theorem rowSerial_input (i : Fin p) :
    (rowSerial C (.inl i)).val = i.val := rfl

@[simp] theorem rowSerial_gate (j : Fin C.size) :
    (rowSerial C (.inr (.inl j))).val = p + j.val := rfl

@[simp] theorem rowSerial_output (o : Fin m) :
    (rowSerial C (.inr (.inr o))).val = p + C.size + o.val := rfl

theorem rowSerial_bijective : Function.Bijective (rowSerial C) := by
  unfold rowSerial
  exact Equiv.bijective _

end Front
