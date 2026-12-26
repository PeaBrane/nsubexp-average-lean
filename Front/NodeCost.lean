import Front.Bounds

/-! Output cardinalities for the recursion in Kintali's Lemma 5.1. -/

namespace Front

theorem node_cost {t l r : ℕ} (ht : 1 ≤ t) (hr : r ≤ l) :
    2 ^ ((2 * t - 1) * r) * (2 * 2 ^ (r + 1) + 2 ^ r) * 2 ^ (t * (2 * (l - r))) =
      5 * 2 ^ ((2 * t) * l) := by
  have exponent : (2 * t - 1) * r + r + t * (2 * (l - r)) = (2 * t) * l := by
    calc
      _ = (2 * t - 1 + 1) * r + (2 * t) * (l - r) := by ring
      _ = (2 * t) * (r + (l - r)) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t), Nat.mul_add]
      _ = _ := by rw [Nat.add_sub_of_le hr]
  calc
    _ = 5 * (2 ^ ((2 * t - 1) * r) * 2 ^ r * 2 ^ (t * (2 * (l - r)))) := by
      rw [Nat.pow_add_one 2 r]
      ring
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add, exponent]

theorem tree_cost (d : ℕ) : (5 : ℕ) ^ d ≤ (2 ^ d) ^ 3 := by
  rw [← Nat.pow_mul, Nat.mul_comm d 3, Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) d

end Front
