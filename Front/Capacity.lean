import Front.Data

namespace Front

open SumsOfProducts

/-- One table position specifies a term, a block, and an assignment outside that block. -/
abbrev Cell {p K : ℕ} (B : Fin K → Set (Fin p)) (N : ℕ) :=
  Fin N × ((i : Fin K) × Visible (B i))

theorem cells {p K N L : ℕ} {B : Fin K → Set (Fin p)} (hB : ∀ i, (B i).ncard = L) :
    Nat.card (Cell B N) = N * (K * 2 ^ (p - L)) := by
  have hv (i : Fin K) : Nat.card (Visible (B i)) = 2 ^ (p - L) := by
    change Nat.card (↥((B i)ᶜ) → 𝔽₂) = _
    rw [Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_compl (B i), Nat.card_fin, hB i,
      Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_prod, Nat.card_fin, Nat.card_sigma]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Packing a table as a Boolean function on its cells preserves every entry. -/
def table_equiv {p K : ℕ} (B : Fin K → Set (Fin p)) (N : ℕ) : Table B N ≃ (Cell B N → Bool) where
  toFun g t := g t.1 t.2.1 t.2.2
  invFun f j i v := f (j, ⟨i, v⟩)
  left_inv _ := rfl
  right_inv f := by
    funext t
    rcases t with ⟨j, ⟨i, v⟩⟩
    rfl

end Front
