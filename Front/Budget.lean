import Front.Source

namespace Front.Source

open Cslib

variable (S : Source)

/-- A uniform size budget at the padded width for the decoder and three witness copies. -/
theorem combined_budget (s : Polynomial ℕ) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
      ∀ x, (S.D x).size + 3 * s.eval x.length + 17 ≤ t (S.width x) := by
  obtain ⟨c, d, hs⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval s)
  refine ⟨fun n ↦ S.c * (n + 1) ^ S.c + S.c + 3 * (c * (n + 1) ^ d) + 17, by fun_prop, ?_⟩
  intro x
  have hw := Nat.add_le_add_right (S.length_le x) 1
  have hD := (S.size x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left S.c (Nat.pow_le_pow_left hw S.c)) S.c)
  have hW := (hs x.length).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw d))
  exact Nat.add_le_add_right (Nat.add_le_add hD (Nat.mul_le_mul_left 3 hW)) 17

end Front.Source
