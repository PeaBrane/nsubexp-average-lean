import Front.GateRank

namespace Front

open SumsOfProducts

theorem square_rank {p K : ℕ} {B : Fin K → Set (Fin p)} {f : (Fin p → 𝔽₂) → ℤ}
    (hK : 2 ≤ K) (hf : Few B (4 * (2 ^ (K ^ 2)) ^ 2) f) :
    Few B (2 ^ (5 * K ^ 2)) (fun z ↦ (f z) ^ 2) := by
  have hs : 4 ≤ K ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hK hK
  have bound : 4 * (2 ^ (K ^ 2)) ^ 2 * (4 * (2 ^ (K ^ 2)) ^ 2) ≤ 2 ^ (5 * K ^ 2) := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [pow_two] using (hf.mul hf).mono bound

end Front
