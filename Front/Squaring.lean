import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.ZMod.Basic

namespace Front

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sum_squares_zero_iff (r : ι → κ → ℤ) :
    (∑ i, ∑ j, (r i j) ^ 2) = 0 ↔ ∀ i j, r i j = 0 := by
  have entries (i : ι) : ∀ j ∈ univ, 0 ≤ (r i j) ^ 2 := fun j _ ↦ sq_nonneg (r i j)
  have rows : ∀ i ∈ univ, 0 ≤ ∑ j, (r i j) ^ 2 := fun i _ ↦ sum_nonneg (entries i)
  constructor
  · intro h i j
    have row := (sum_eq_zero_iff_of_nonneg rows).mp h i (mem_univ i)
    have entry := (sum_eq_zero_iff_of_nonneg (entries i)).mp row j (mem_univ j)
    simpa [pow_two] using entry
  · intro h
    simp [h]

/-- The size bound keeps the sum in the canonical residue interval, even for composite M. -/
theorem sum_squares_mod_zero_iff (r : ι → κ → ℤ) {M b : ℕ} (_hM : 0 < M)
    (hr : ∀ i j, |r i j| ≤ (b : ℤ)) (room : Fintype.card ι * Fintype.card κ * b ^ 2 < M) :
    ((∑ i, ∑ j, (r i j) ^ 2 : ℤ) : ZMod M) = 0 ↔ ∀ i j, r i j = 0 := by
  have nonneg : 0 ≤ ∑ i, ∑ j, (r i j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg (r i j)
  have small : (∑ i, ∑ j, (r i j) ^ 2) < (M : ℤ) := by
    calc
      _ ≤ ∑ _i : ι, ∑ _j : κ, (b : ℤ) ^ 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sq_le_sq.mpr ((hr i j).trans (le_abs_self _))
      _ = (Fintype.card ι : ℤ) * Fintype.card κ * (b : ℤ) ^ 2 := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
      _ < (M : ℤ) := by exact_mod_cast room
  rw [← sum_squares_zero_iff r, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.dvd_iff_emod_eq_zero, Int.emod_eq_of_lt nonneg small]

end Front
