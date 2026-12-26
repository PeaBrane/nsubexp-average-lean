import Front.Rows
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum

namespace Front

open Cslib.Circuits

variable {p g m : ℕ}

/-- Inputs occupy the first `p` positions, followed by gates in program order. -/
def wireSerial : Wire p g → Fin (p + g) :=
  (Wire.equiv p g).trans finSumFinEquiv

theorem wireSerial_injective (p g : ℕ) : Function.Injective (wireSerial (p := p) (g := g)) :=
  ((Wire.equiv p g).trans finSumFinEquiv).injective

variable (C : Circuit Boolean.signature p m)

private def rowEquiv : RowIndex C ≃ Fin (p + C.size + m) :=
  ((Equiv.sumAssoc (Fin p) (Fin C.size) (Fin m)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin m)))).trans finSumFinEquiv

/-- The row numbering appends the output equations after the wire equations. -/
def rowSerial : RowIndex C → Fin (p + C.size + m) := rowEquiv C

theorem rowSerial_injective : Function.Injective (rowSerial C) := (rowEquiv C).injective

end Front
