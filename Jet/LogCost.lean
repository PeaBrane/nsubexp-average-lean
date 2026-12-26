import Jet.Check
import Jet.Parameters

/-! Bounds on verifier costs in terms of binary input lengths. -/

namespace Jet.Chain

private theorem succ_fits (n : ℕ) : n + 1 ≤ 2 ^ logSize n :=
  Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

private theorem clog_succ_bound {n a : ℕ} (h : n ≤ 2 ^ a) : Nat.clog 2 (n + 1) ≤ a + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
  omega

theorem parity_le (n : ℕ) : parityCost n ≤ 1000 * logSize n := by
  have hs : (n + 1) ^ 2 ≤ 2 ^ (logSize n * 2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (succ_fits n) 2
  have h := clog_succ_bound hs
  unfold parityCost
  unfold logSize at h ⊢
  omega

theorem all_le (n : ℕ) : allCost n ≤ 1000 * logSize n := by
  have h : Nat.clog 2 (n + 2) ≤ logSize n + 1 := clog_succ_bound (succ_fits n)
  unfold allCost
  unfold logSize at h ⊢
  omega

theorem odd_room {u w d loss D e : ℕ} (lo : 1000000 * e ≤ D)
    (budget : 1000000 * (logSize u + logSize w + logSize d + loss + 1) ≤ D) :
    e + 2 + 100000 * (logSize u + logSize w + logSize d + (e + 1)) + loss ≤ D := by
  have h := Nat.add_le_add lo budget
  omega

end Jet.Chain
