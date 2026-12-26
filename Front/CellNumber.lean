import Front.SkipBlock
import Front.BitNumber
import Front.Fit
import Front.Shape
import Front.WireSerial
import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit dense numbering of wire-table entries. The visible bits are
stored in increasing coordinate order, least significant first. -/
namespace Front
open SumsOfProducts Cslib.Circuits

theorem layout_room (p : ℕ) : blockCount p * wordLen p ≤ p :=
  (Nat.mul_le_mul_right _ (show blockCount p ≤ 2 * blockCount p by omega)).trans
    (Nat.mul_div_le p _)

def cellCount (p : ℕ) := 2 ^ (blockCount p ^ 2) * (blockCount p * 2 ^ (p - wordLen p))

theorem cellCount_eq (p : ℕ) : cellCount p = Nat.card (BitIndex p) :=
  (cells (N := 2 ^ (blockCount p ^ 2)) (layoutAt_spec p).2).symm

variable {p : ℕ}

def cellNumber (z : BitIndex p) : Fin (cellCount p) :=
  finProdFinEquiv (z.1, finProdFinEquiv (z.2.1,
    bitNumber (z.2.2 ∘ skipBlock (layout_room p) z.2.1)))

theorem cellNumber_injective (p : ℕ) : Function.Injective (cellNumber (p := p)) := by
  rintro ⟨j, i, v⟩ ⟨k, t, w⟩ eq
  unfold cellNumber at eq
  obtain ⟨ej, er⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  obtain ⟨ei, eb⟩ := Prod.mk.inj (finProdFinEquiv.injective er)
  change j = k at ej
  change i = t at ei
  subst k t
  have same : v ∘ skipBlock (layout_room p) i = w ∘ skipBlock (layout_room p) i :=
    bitNumber_injective _ eb
  have vw : v = w := by
    funext x
    obtain ⟨y, rfl⟩ := (skipBlock (layout_room p) i).surjective x
    exact congrFun same y
  rw [vw]

abbrev Slot (p g : ℕ) := Wire p g × BitIndex p

def slot {g : ℕ} (a : Slot p g) : Fin ((p + g) * cellCount p) :=
  finProdFinEquiv (wireSerial a.1, cellNumber a.2)

theorem slot_injective (p g : ℕ) : Function.Injective (slot (p := p) (g := g)) := by
  intro x y eq
  obtain ⟨hw, hc⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  exact Prod.ext (wireSerial_injective _ _ hw) (cellNumber_injective _ hc)

theorem slot_val {g : ℕ} (a : Slot p g) :
    (slot a).val = (cellNumber a.2).val + cellCount p * (wireSerial a.1).val := rfl

end Front
