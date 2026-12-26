import Blocks.Scale

/-! Numerical hypotheses of Kintali's Lemma 5.1. -/
namespace Front
open SumsOfProducts Filter

def prefixWidth (a : ℕ) := 128 * (a + 1) - 1

/-- The same invariant recurs with half the words, absorbing the lost prefix.
At the endpoint it still guarantees 2^14 omitted positions per index bit. -/
theorem descend_omissions (t a s : ℕ) (ht : 1 ≤ t) (ha : 1 ≤ a)
    (room : 2 ^ 14 * (2 * t) ^ 11 * a ≤ s) :
    let r := prefixWidth a
    8 * (a + r) ≤ s - r ∧
    2 ^ 14 * t ^ 11 * (a + 2 * r) ≤ (s - r) / 4 := by
  intro r
  have hr : r ≤ 255 * a := by dsimp only [r, prefixWidth]; omega
  have big : 1 ≤ t ^ 11 := Nat.one_le_pow _ _ ht
  have hra : r ≤ 255 * (t ^ 11 * a) :=
    hr.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left a big))
  have bound : 33554432 * (t ^ 11 * a) ≤ s := by
    convert room using 1
    ring
  have hr' : t ^ 11 * r ≤ 255 * (t ^ 11 * a) :=
    (Nat.mul_le_mul_left (t ^ 11) hr).trans_eq (mul_left_comm ..)
  have ha' : a ≤ t ^ 11 * a := Nat.le_mul_of_pos_left _ big
  refine ⟨by omega, (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2 ?_⟩
  rw [mul_assoc (2 ^ 14) (t ^ 11) (a + 2 * r), mul_add (t ^ 11), mul_left_comm (t ^ 11) 2]
  omega

/-- Five blocks of K² index bits leave at least half the coordinates outside
the K distinguished words. -/
theorem enough_coordinates :
    ∀ᶠ n : ℕ in atTop, let K := blockCount n
    2 ^ 16 * K ^ 11 * (5 * K ^ 2) ≤ n / (2 * K) := by
  filter_upwards [tendsto_blockCount.eventually (eventually_ge_atTop 2),
      eventually_ge_atTop 1] with n hk hn
  let k := blockCount n
  have h : 2 ≤ k := hk
  have pow : k ^ 64 ≤ n := by
    dsimp only [k, blockCount]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ 64)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have low : 2 ^ 16 * 10 ≤ k ^ 50 :=
    (by decide : (2 : ℕ) ^ 16 * 10 ≤ 2 ^ 50).trans (Nat.pow_le_pow_left h 50)
  apply (Nat.le_div_iff_mul_le (show 0 < 2 * k by omega)).2
  calc
    _ = 2 ^ 16 * 10 * k ^ 14 := by dsimp [k]; ring
    _ ≤ k ^ 50 * k ^ 14 := Nat.mul_le_mul_right _ low
    _ = k ^ 64 := (pow_add _ 50 14).symm
    _ ≤ n := pow

end Front
