import Front.RowFactor
import Front.Shape

namespace Front
open SumsOfProducts

abbrev SquareTerm (K : ℕ) :=
  RowTerm (2 ^ (K ^ 2)) × RowTerm (2 ^ (K ^ 2))

abbrev ChunkTerm (K : ℕ) := (Fin (K^2) → 𝔽₂) × SquareTerm K

def termWidth (K : ℕ) := 4 + 5 * K ^ 2

theorem chunkTerm_size (K : ℕ) :
    Fintype.card (ChunkTerm K) = 2 ^ termWidth K := by
  simp only [ChunkTerm, SquareTerm, RowTerm, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, show (4 : ℕ) = 2^2 by decide, ← pow_add]
  congr 1
  unfold termWidth
  ring

theorem termWidth_bound {K : ℕ} (h : 2 ≤ K) : termWidth K ≤ 6 * K ^ 2 := by
  have : 4 ≤ K ^ 2 := Nat.pow_le_pow_left h 2
  unfold termWidth
  omega

end Front
