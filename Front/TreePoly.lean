import Front.TreeBudget

namespace Front
open SumsOfProducts

private theorem rankDepth_allowance (D : ℕ) :
    rankDepth (D+1) + 3 + (3*D+1) ≤ (D+2)^5 := by
  unfold rankDepth
  ring_nf
  omega

theorem core_rows_poly : ∃ C : ℕ, ∀ {p : ℕ}, Fits p →
    widthFactor (Nat.log 2 p / 64) ≤ (p+2)^C ∧
    depthLimit (coreBits p) (Nat.log 2 p / 64) ≤ (p+2)^C := by
  refine ⟨6, ?_⟩
  intro p h
  let d := Nat.log 2 p / 64
  have bits : coreBits p ≤ p :=
    (Nat.mul_le_mul_left (blockCount p) h.room).trans
      (h.words.trans (Nat.sub_le p (blockCount p ^ 2)))
  have four : 4^d ≤ p+2 := calc
    _ = (2^d)^2 := by rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, Nat.mul_comm 2 d, pow_mul]
    _ ≤ p := h.fit
    _ ≤ p+2 := Nat.le_add_right _ _
  have five : 5^d ≤ (p+2)^2 := calc
    _ ≤ (4^2)^d := Nat.pow_le_pow_left (by decide : 5 ≤ (4 : ℕ)^2) d
    _ = (4^d)^2 := by rw [← pow_mul, Nat.mul_comm 2 d, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left four 2
  constructor
  · have scale : 12 ≤ (p+2)^4 :=
      (by decide : 12 ≤ (2 : ℕ)^4).trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) 4)
    exact (Nat.mul_le_mul scale five).trans_eq (pow_add (p+2) 4 2).symm
  · have depth := (rankDepth_allowance (coreBits p)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right bits 2) 5)
    exact (Nat.mul_le_mul four depth).trans_eq (pow_succ' (p+2) 5).symm

end Front
