import Jet.Check

/-! # Circuits for operations on at most three field elements -/

namespace Jet.Chain

open Cslib

/-- Each bit of a constant field element takes one constant gate. -/
theorem Bits.constant {w : ℕ} (hw : w ≠ 0) (n : ℕ) (c : BinaryField w) :
    Bits hw (fun _ : BitString n ↦ c) 1 :=
  fun j ↦ easy_const n (BinaryField.equivBits hw c j)

/-- Each output bit is a Boolean function of the three concatenated input blocks. -/
theorem Bits.ternary {n w a : ℕ} {hw : w ≠ 0} {f g h : BitString n → BinaryField w}
    (hf : Bits hw f a) (hg : Bits hw g a) (hh : Bits hw h a)
    (op : BinaryField w → BinaryField w → BinaryField w → BinaryField w) :
    Bits hw (fun x ↦ op (f x) (g x) (h x)) (bitsCost w + a) := by
  let e : (Fin 3 → BinaryField w) ≃ BitString (3 * w) :=
    BitString.pointEquiv (BinaryField.equivBits hw).toEquiv
  let u : BitString n → Fin 3 → BinaryField w := fun x ↦ ![f x, g x, h x]
  have low (i : Fin 3) : Bits hw (fun x ↦ u x i) a := by
    have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl
    · exact hf
    · exact hg
    · exact hh
  have packed (i : Fin (3 * w)) : Easy (fun x ↦ e (u x) i) a :=
    low (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  intro j
  let test : BooleanFunction (3 * w) := fun z ↦
    BinaryField.equivBits hw (op (e.symm z 0) (e.symm z 1) (e.symm z 2)) j
  have ht : Easy test (bitsCost w) := any_circuit test
  have applied := ht.subst (fun x ↦ e (u x)) packed
  simp only [test, Equiv.symm_apply_apply] at applied
  exact applied

/-- Apply any binary field operation at the same depth cost. -/
theorem Bits.binary {n w a : ℕ} {hw : w ≠ 0} {f g : BitString n → BinaryField w}
    (hf : Bits hw f a) (hg : Bits hw g a) (op : BinaryField w → BinaryField w → BinaryField w) :
    Bits hw (fun x ↦ op (f x) (g x)) (bitsCost w + a) :=
  hf.ternary hg hf (fun x y _ ↦ op x y)

/-- Apply any unary field operation at the same depth cost. -/
theorem Bits.unary {n w a : ℕ} {hw : w ≠ 0} {f : BitString n → BinaryField w}
    (hf : Bits hw f a) (op : BinaryField w → BinaryField w) :
    Bits hw (fun x ↦ op (f x)) (bitsCost w + a) :=
  hf.binary hf (fun x _ ↦ op x)

end Jet.Chain
