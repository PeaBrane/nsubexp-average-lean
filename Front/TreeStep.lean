import Front.TreeBudget

namespace Front

theorem widthFactor_step (d : ℕ) : max (5 * widthFactor d) 12 ≤ widthFactor (d + 1) := by
  unfold widthFactor
  apply max_le
  · rw [pow_succ]
    exact le_of_eq (by ring)
  · exact Nat.le_mul_of_pos_right 12 (by positivity)

theorem depthLimit_step {D d a b c q : ℕ} (ha : a ≤ depthLimit D d) (hb : b ≤ depthLimit D d)
    (hc : c ≤ depthLimit D d) (hq : q ≤ D + 1) :
    a + b + c + (rankDepth q + 3) ≤ depthLimit D (d + 1) := by
  have extra : rankDepth q + 3 ≤ depthLimit D d := by
    unfold depthLimit
    calc
      _ ≤ rankDepth (D + 1) + 3 := Nat.add_le_add_right (rankDepth_mono hq) 3
      _ ≤ rankDepth (D + 1) + 3 + (3 * D + 1) := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ ≤ depthLimit D d + depthLimit D d + depthLimit D d + depthLimit D d :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) extra
    _ = depthLimit D (d + 1) := by
      unfold depthLimit
      rw [pow_succ]
      ring

end Front
