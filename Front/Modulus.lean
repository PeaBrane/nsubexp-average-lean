import Front.Rows
import SumsOfProducts.Definitions

namespace Front

open SumsOfProducts Cslib.Circuits

theorem modulus_room {p K m : ℕ} (C : Circuit Boolean.signature p m) :
    Fintype.card (Fin p → 𝔽₂) * Fintype.card (RowIndex C) * (4 * (2 ^ (K ^ 2)) ^ 2) ^ 2 <
      2 ^ (2 * p + C.size + m + 4 * K ^ 2 + 4) := by
  have rows : Fintype.card (RowIndex C) < 2 ^ (p + (C.size + m)) := by
    simp only [RowIndex, Fintype.card_sum, Fintype.card_fin]
    exact Nat.lt_two_pow_self
  have square : (4 * (2 ^ (K ^ 2)) ^ 2) ^ 2 = 2 ^ ((2 + K ^ 2 * 2) * 2) := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_mul]
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, square]
  calc
    _ < 2 ^ p * 2 ^ (p + (C.size + m)) * 2 ^ ((2 + K ^ 2 * 2) * 2) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left rows (by positivity)) (by positivity)
    _ = _ := by
      rw [← pow_add, ← pow_add]
      exact congrArg (fun e : ℕ ↦ (2 : ℕ) ^ e) (by omega)

end Front
