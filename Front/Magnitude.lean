import Front.Local
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs

namespace Front
open Cslib.Circuits

def Tiny {X : Type} (A : ℕ) (z : X → ℤ) : Prop := ∀ x, |z x| ≤ (A : ℤ)

theorem bitInt_bound (b : Bool) : |bitInt b| ≤ 1 := by
  cases b <;> simp [bitInt]

theorem wireOp_bound {A : ℕ} (h : 1 ≤ A) (o : Boolean.Op)
    (x : Fin (Boolean.signature.Arity o) → ℤ) (hx : ∀ i, |x i| ≤ (A : ℤ)) :
    |wireOp o x| ≤ (3 : ℤ) * (A : ℤ) ^ 2 := by
  have hsq : (A : ℤ) ≤ (A : ℤ) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (by omega) (by omega)
  have hmul (i j : Fin (Boolean.signature.Arity o)) : |x i * x j| ≤ (A : ℤ) ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hx i) (hx j) (abs_nonneg _) (by omega)
  cases o with
  | const b => exact (bitInt_bound b).trans (by omega)
  | not =>
    change |1 - x 0| ≤ _
    rw [sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_one, abs_neg]
    have h₀ := hx 0
    omega
  | and => exact (hmul 0 1).trans (by omega)
  | or =>
    change |x 0 + x 1 - x 0 * x 1| ≤ _
    rw [sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    have hadd := (abs_add_le (x 0) (x 1)).trans (add_le_add (hx 0) (hx 1))
    have hprod := hmul 0 1
    omega

/-- Each product contributes at most one in absolute value, even for an empty index set. -/
theorem abs_sum_prod_le {N : ℕ} {ι : Type*} [Fintype ι] (g : Fin N → ι → ℤ)
    (hg : ∀ j i, |g j i| ≤ 1) : |∑ j, ∏ i, g j i| ≤ (N : ℤ) := by
  calc
    _ ≤ ∑ j, |∏ i, g j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, (1 : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hg j i)
    _ = (N : ℤ) := by simp

end Front
