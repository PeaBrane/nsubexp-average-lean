import Front.Data
import Front.Layout

namespace Front

variable {p K L : ℕ}

/-- Number the visible coordinates in increasing order, skipping the interval of block i. -/
def skipBlock (fit : K * L ≤ p) (i : Fin K) : Fin (p - L) ≃ {t : Fin p // t ∉ blocks p K L i} :=
  have top : i.val * L + L ≤ p := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L (show i.val.succ ≤ K from i.isLt)).trans fit
  let up (x : ℕ) := if x < i.val * L then x else x + L
  let down (x : ℕ) := if x < i.val * L then x else x - L
  have outside (x : {t : Fin p // t ∉ blocks p K L i}) :
      ¬ (i.val * L ≤ x.val.val ∧ x.val.val < i.val * L + L) := x.property
  { toFun := fun t ↦
      ⟨⟨up t.val, by dsimp only [up]; split <;> omega⟩, by
        change ¬ (i.val * L ≤ up t.val ∧ up t.val < i.val * L + L)
        dsimp only [up]
        split <;> omega⟩
    invFun := fun x ↦
      ⟨down x.val.val, by
        have hx := outside x
        dsimp only [down]
        split <;> omega⟩
    left_inv := by
      intro t
      apply Fin.ext
      change down (up t.val) = t.val
      dsimp only [down, up]
      split_ifs <;> omega
    right_inv := by
      intro x
      have hx := outside x
      apply Subtype.ext
      apply Fin.ext
      change up (down x.val.val) = x.val.val
      dsimp only [up, down]
      split_ifs <;> omega }

theorem skipBlock_val (fit : K * L ≤ p) (i : Fin K) (t : Fin (p - L)) :
    (skipBlock fit i t).val.val = if t.val < i.val * L then t.val else t.val + L := rfl

end Front
