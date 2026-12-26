import Jet.Suffix

/-! Honest interpolation and the short-field error bound for a fixed tuple.
No assumption about a generator or uniformity of its outputs is used here. -/
namespace Jet.SuffixTest
open Polynomial Finset

variable {K X : Type*} [Field K] [Fintype K] {s m : ℕ}
    (step : ℕ → X → K → X) (op : ℕ → X → K → K → K)
    (claim truth : ℕ → X → K) (R P : ℕ → X → K[X])

theorem honest_interpolation
    (sites : Finset K) (many : s < sites.card)
    (hr : ∀ j < m, ∀ x, (R j x).natDegree ≤ s)
    (hp : ∀ j < m, ∀ x, (P j x).natDegree ≤ s)
    (hline : ∀ j < m, ∀ x a, (P j x).eval a = truth j (step j x a))
    (hrec : ∀ j < m, ∀ x, truth (j+1) x = op j x ((P j x).eval 0) ((P j x).eval 1))
    (agree : ∀ j < m, ∀ x, ∀ a ∈ sites, (R j x).eval a = truth j (step j x a))
    (x : X) (u : Fin m → K) : (ofLines step op truth truth R).accepts m x u := by
  classical
  induction m generalizing x with
  | zero => simp [accepts, ofLines]
  | succ j ih =>
    have lt : j < j+1 := Nat.lt_succ_self _
    have eq : R j x = P j x := by
      by_contra ne
      have small := Polynomial.card_filter_eval_eq_eval_le ne (hr j lt x) (hp j lt x) univ
      apply many.not_ge
      refine (Finset.card_le_card ?_).trans small
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (agree j lt x a ha).trans (hline j lt x a).symm⟩
    rw [accepts]
    refine ⟨?_, ih (fun i hi => hr i (hi.trans lt)) (fun i hi => hp i (hi.trans lt))
      (fun i hi => hline i (hi.trans lt)) (fun i hi => hrec i (hi.trans lt))
      (fun i hi => agree i (hi.trans lt)) _ _⟩
    change truth (j+1) x = op j x ((R j x).eval 0) ((R j x).eval 1) ∧
      (R j x).eval (u 0) = truth j (step j x (u 0))
    rw [eq]
    exact ⟨hrec j lt x,hline j lt x _⟩

theorem short_field_error
    (len : m ≤ s) (fieldSize : 8 * s ^ 2 ≤ Fintype.card K)
    (hr : ∀ j < m, ∀ x, (R j x).natDegree ≤ s)
    (hp : ∀ j < m, ∀ x, (P j x).natDegree ≤ s)
    (hline : ∀ j < m, ∀ x a, (P j x).eval a = truth j (step j x a))
    (hrec : ∀ j < m, ∀ x, truth (j+1) x = op j x ((P j x).eval 0) ((P j x).eval 1))
    {x : X} (falseStart : claim m x ≠ truth m x) :
    8 * (ofLines step op claim truth R).count m x ≤ Fintype.card K ^ m := by
  have count := polynomial_soundness step op claim truth R P hr hp hline hrec falseStart
  refine (Nat.mul_le_mul_left 8 count).trans ?_
  cases m with
  | zero => simp
  | succ j =>
    have bound : 8 * ((j+1) * s) ≤ Fintype.card K :=
      (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right s len)).trans (by simpa [sq] using fieldSize)
    rw [← mul_assoc, Nat.succ_sub_one, pow_succ']
    exact Nat.mul_le_mul_right _ bound

end Jet.SuffixTest
