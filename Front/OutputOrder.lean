import Front.SumRegisters

namespace Front
open SumsOfProducts

variable {p : ℕ} (h : Fits p) (out : CoreWords p ≃ Fin (2 ^ coreBits p)) (rows : ℕ)

include h in
theorem outputCount_eq :
    rows * 2 ^ coreBits p * 2 ^ freeBits p = sumCount (p, rows) := by
  change _ = rows * 2 ^ shaved p
  rw [mul_assoc, mul_comm (2 ^ coreBits p)]
  have fix : Fintype.card (Extra p × RestWords p) = 2 ^ freeBits p :=
    (Fintype.card_congr (freeNumber p)).trans (Fintype.card_fin _)
  rw [← fix, ← core_card, core_volume h]

def outputOrder :
    (Fin rows × CoreWords p) × Fin (2 ^ freeBits p) ≃ Fin (sumCount (p, rows)) :=
  (productOrder (productOrder (Equiv.refl (Fin rows)) out).symm (Equiv.refl _)).symm.trans
    (finCongr (outputCount_eq h rows))

theorem outputOrder_index (r : Fin rows) (x : CoreWords p) (u : Fin (2 ^ freeBits p)) :
    (outputOrder h out rows ((r,x),u)).val =
      productIndex p (2 ^ coreBits p) r.val (out x).val u.val := by
  change ((productOrder (productOrder (Equiv.refl (Fin rows)) out).symm
    (Equiv.refl (Fin (2 ^ freeBits p)))).symm ((r,x),u)).val = _
  rw [productOrder_index, productOrder_index]
  rfl

include h in
theorem output_sum {R : Type} [CommRing R] (v : ℕ → R) :
    ∑ i : Fin (sumCount (p, rows)), v i.val =
      ∑ r : Fin rows, ∑ u : Fin (2 ^ freeBits p), ∑ x : CoreWords p,
        v (productIndex p (2 ^ coreBits p) r.val (out x).val u.val) := by
  rw [← (outputOrder h out rows).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp only [outputOrder_index]

end Front
