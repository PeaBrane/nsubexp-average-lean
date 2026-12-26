import Front.CellNumber
import Front.TapeFill

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p m : ℕ} (C : Circuit Boolean.signature p m)

/-- Each slot reads a single bit after the circuit certificate. A short
or otherwise malformed string still defines a total family of tables. -/
def unpack (start : ℕ) (w : List Bool) : WireTables C (layoutAt p) :=
  fun wire j i v => w.getD (start + (slot (p := p) (g := C.size) (wire, j, ⟨i,v⟩)).val) false

theorem unpack_exists (T : WireTables C (layoutAt p)) (head : List Bool) (n : ℕ)
    (fits : head.length + (p + C.size) * cellCount p ≤ n) :
    ∃ w : List Bool, w.length = n ∧ w.take head.length = head ∧
      unpack C head.length w = T := by
  let bits (a : Slot p C.size) := T a.1 a.2.1 a.2.2.1 a.2.2.2
  have inj : Function.Injective (fun a : Slot p C.size => (slot a).val) :=
    fun _ _ h => slot_injective p C.size (Fin.ext h)
  obtain ⟨w, hw, take, cells⟩ := fill_tape _ inj bits head n (by omega)
    (fun a => (Nat.add_lt_add_left (slot a).isLt head.length).trans_le fits)
  refine ⟨w, hw, take, ?_⟩
  funext wire j i v
  exact cells (wire, j, ⟨i, v⟩)

end Front
