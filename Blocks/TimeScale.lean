import Shared.Complexity.Definitions.CircuitClasses

/-! Delayed padding absorbs both exponential payload cost and polynomial overhead. -/

namespace Delay

open Filter

/-- Each fixed power of every admitted payload length eventually fits in the padded length. -/
def slow (G : ℕ → ℕ → Prop) : Prop :=
  ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, G n m → m ^ i ≤ n

theorem scale_time {G : ℕ → ℕ → Prop} (h : slow G) (a b r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, G n m →
      (n + 2 ^ (m ^ a) + 2) ^ b ≤ 2 ^ (Nat.findGreatest (fun z ↦ z ^ r ≤ n) n) := by
  have exp : ∀ᶠ k : ℕ in atTop, k ^ (2 * r) < 2 ^ k := by
    have lim := tendsto_pow_const_div_const_pow_of_one_lt (2 * r) one_lt_two
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact_mod_cast (div_lt_one (by positivity)).1 hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 exp
  filter_upwards [h (a * (2 * r)), eventually_ge_atTop ((2 : ℕ) ^ (N + 2 * b + 3))]
    with n small hn
  intro m hm
  have npos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have large : N + 2 * b + 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  -- The larger exponent controls both terms, and its square absorbs the overhead.
  let t := max (Nat.log 2 n) (m ^ a)
  have hl : Nat.log 2 n ≤ t := le_max_left _ _
  have ht : (t ^ 2) ^ r ≤ n := by
    rw [← pow_mul]
    unfold t
    rcases le_total (Nat.log 2 n) (m ^ a) with hcase | hcase
    · rw [max_eq_right hcase, ← pow_mul]
      exact small m hm
    rw [max_eq_left hcase]
    exact (hN (Nat.log 2 n) (by omega)).le.trans (Nat.pow_log_le_self 2 npos.ne')
  have hn' : n < 2 ^ t * 2 := by
    rw [← pow_succ]
    exact (Nat.lt_pow_succ_log_self one_lt_two n).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hl))
  have hm' : 2 ^ (m ^ a) ≤ (2 : ℕ) ^ t := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have base : n + 2 ^ (m ^ a) + 2 ≤ 2 ^ (t + 3) := by
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    omega
  have cost : (t + 3) * b ≤ t ^ 2 := calc
    _ ≤ (t + t) * b := Nat.mul_le_mul_right b (by omega)
    _ = t * (2 * b) := by ring
    _ ≤ t * t := Nat.mul_le_mul_left t (by omega)
    _ = t ^ 2 := (pow_two t).symm
  refine (Nat.pow_le_pow_left base b).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by decide) (cost.trans ?_)
  exact Nat.le_findGreatest ((Nat.le_self_pow (by omega : r ≠ 0) (t ^ 2)).trans ht) ht

end Delay
