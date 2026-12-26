import Front.Trace
import Front.Squaring
import Front.Magnitude
import Mathlib.Data.Fintype.Sum

/-! The same local equations specify a unique trace and its false outputs.
The entries can be arbitrary integers, including on invalid certificates. -/
namespace Front
open Cslib.Circuits
variable {n m : ℕ} (C : Circuit Boolean.signature n m)

abbrev RowIndex := Fin n ⊕ Fin C.size ⊕ Fin m

def rowError (x : Fin n → Bool) (v : Wire n C.size → ℤ) : RowIndex C → ℤ
  | .inl i => v (.input i) - bitInt (x i)
  | .inr (.inl g) =>
      v (.gate g) - wireOp (C.program.lines g).op (v ∘ (C.program.lines g).wires)
  | .inr (.inr o) => v (C.outputs o)

theorem row_zero_iff (x : Fin n → Bool) (v : Wire n C.size → ℤ) :
    (∀ i, rowError C x v i = 0) ↔
    v = bitInt ∘ C.program.trace Boolean.interpretation x ∧
      ∀ o, C.eval Boolean.interpretation x o = false := by
  constructor
  · intro h
    have hv := (wire_equations_iff C x v).mp
      ⟨fun i => sub_eq_zero.mp (h (.inl i)), fun g => sub_eq_zero.mp (h (.inr (.inl g)))⟩
    refine ⟨hv, fun o => ?_⟩
    have ho : v (C.outputs o) = 0 := h (.inr (.inr o))
    rw [hv] at ho
    change bitInt (C.eval Boolean.interpretation x o) = 0 at ho
    cases he : C.eval Boolean.interpretation x o <;> simp [he, bitInt] at ho ⊢
  · rintro ⟨hv, out⟩ (i | (g | o))
    · exact sub_eq_zero.mpr (((wire_equations_iff C x v).mpr hv).1 i)
    · exact sub_eq_zero.mpr (((wire_equations_iff C x v).mpr hv).2 g)
    · rw [rowError, hv]
      change bitInt (C.eval Boolean.interpretation x o) = 0
      rw [out]
      rfl

theorem row_bound (x : Fin n → Bool) (v : Wire n C.size → ℤ)
    {N : ℕ} (hN : 1 ≤ N) (hv : Tiny N v) (i : RowIndex C) :
    |rowError C x v i| ≤ ((4 * N ^ 2 : ℕ) : ℤ) := by
  have hs : (N : ℤ) ≤ (N : ℤ) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (by omega) (by omega)
  push_cast
  rcases i with i | (g | o)
  · rw [rowError, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    have u := hv (.input i)
    have t := bitInt_bound (x i)
    omega
  · rw [rowError, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    have u := hv (.gate g)
    have t := wireOp_bound hN (C.program.lines g).op (v ∘ (C.program.lines g).wires)
      (fun _ => hv _)
    omega
  · exact (hv (C.outputs o)).trans (by omega)

theorem residue_iff {ι : Type} [Fintype ι] (x : ι → Fin n → Bool)
    (v : ι → Wire n C.size → ℤ) {M N : ℕ} (hN : 1 ≤ N) (hv : ∀ z, Tiny N (v z))
    (room : Fintype.card ι * Fintype.card (RowIndex C) * (4 * N ^ 2) ^ 2 < M) :
    ((∑ z, ∑ i, rowError C (x z) (v z) i ^ 2 : ℤ) : ZMod M) = 0 ↔
      ∀ z, v z = bitInt ∘ C.program.trace Boolean.interpretation (x z) ∧
        ∀ o, C.eval Boolean.interpretation (x z) o = false := by
  rw [sum_squares_mod_zero_iff (fun z => rowError C (x z) (v z))
    (Nat.zero_lt_of_lt room) (fun z => row_bound C (x z) (v z) hN (hv z)) room]
  exact forall_congr' (fun z => row_zero_iff C (x z) (v z))

end Front
