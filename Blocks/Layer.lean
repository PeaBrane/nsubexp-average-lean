import SumsOfProducts.Formulas

set_option autoImplicit false

namespace SumsOfProducts

theorem layers_of_depth {n k r A : ℕ} {d : ℝ} {f : BoolFun (Fin n)}
    (h : HasDepth f d) (hr : r ≤ A) (hd : d ≤ ((r * k : ℕ) : ℝ)) :
    IsLayered r ((2 ^ k) ^ A) (2 ^ k) f := by
  have size : 1 * (2 ^ k) ^ r ≤ (2 ^ k) ^ A := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by positivity) hr
  obtain ⟨S, layers, computes⟩ := exists_layers (r := r) (k := k) (K := 2 ^ k) le_rfl
    (.singleton Nat.one_pos (h.mem hd)) size
  exact ⟨S, layers, computes rfl⟩

theorem view_small {n σ e K : ℕ} (he : 1 ≤ e) (hk : 2 ^ e ≤ K)
    (h : σ ^ e * K ≤ (2 * n) ^ e) : σ ≤ n := by
  have hpow : (2 * σ) ^ e ≤ (2 * n) ^ e := by
    rw [mul_pow, Nat.mul_comm (2 ^ e)]
    exact (Nat.mul_le_mul_left (σ ^ e) hk).trans h
  have hmul := (Nat.pow_le_pow_iff_left (n := e) (by omega)).1 hpow
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

end SumsOfProducts
