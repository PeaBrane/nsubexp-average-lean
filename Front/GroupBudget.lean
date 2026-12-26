import Front.SiblingData

namespace Front

theorem groupWidth_bound {m t k h w1 w2 w3 : ℕ} (eq : m = 2 * t)
    (l : w1 ≤ h * k) (r : w2 ≤ h * k) (d : w3 ≤ h * k) :
    groupWidth m t k w1 w2 w3 ≤ max (5 * h) 12 * (k * t) := by
  unfold groupWidth
  apply max_le
  · calc
      _ ≤ m * (h * k) + m * (h * k) + t * (h * k) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left m l) (Nat.mul_le_mul_left m r))
          (Nat.mul_le_mul_left t d)
      _ = 5 * h * (k * t) := by rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  · calc
      _ = 12 * (k * t) := by rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

theorem rankDepth_mono {m n : ℕ} (h : m ≤ n) : rankDepth m ≤ rankDepth n := by
  unfold rankDepth
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 3)) 2

theorem FitsRows.mono {n k h w : ℕ} {cs : RowCode} (ok : FitsRows n k h cs) (le : h ≤ w) :
    FitsRows n k w cs :=
  ⟨ok.1.trans le, ok.2.1.trans le, ok.2.2.mono le⟩

theorem FitsRows.repeated {n k w : ℕ} {cs : RowCode} (ok : FitsRows n k w cs) (g : ℕ) :
    FitsRows (g * n) (g * k) (g * w) (repeatRows g cs) :=
  ⟨Nat.mul_le_mul_left g ok.1, Nat.mul_le_mul_left g ok.2.1, ok.2.2.repeated g⟩

end Front
