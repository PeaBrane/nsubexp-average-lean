import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer rates for the ratio scale in AI Complexity Notes, Paper 4.
The scale has positive indices. We extend both rates to zero by the value one. -/

namespace Jet

open Filter
open scoped Topology

/-- The ratio scale's integer bound A_rat. -/
def ratioRate (i : ℕ) : ℕ := if i = 0 then 1 else 2 ^ i / i

/-- The slow rate used in the comparison with the counting argument. -/
def slowRate (i : ℕ) : ℕ := 2 ^ (i / 2)

theorem ratioRate_eq {i : ℕ} (hi : 0 < i) : ratioRate i = 2 ^ i / i :=
  if_neg hi.ne'

theorem ratioRate_monotone : Monotone ratioRate := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  by_cases hi : i = 0
  · subst i
    decide
  have hp : 0 < i := Nat.pos_of_ne_zero hi
  rw [ratioRate_eq hp, ratioRate_eq (Nat.succ_pos i), Nat.le_div_iff_mul_le (Nat.succ_pos i)]
  calc
    _ ≤ 2 ^ i / i * (i * 2) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ i / i * i * 2 := (mul_assoc _ _ _).symm
    _ ≤ 2 ^ i * 2 := Nat.mul_le_mul_right 2 (Nat.div_mul_le_self _ _)
    _ = _ := (pow_succ 2 i).symm

private theorem square_le_two_pow {i : ℕ} (hi : 4 ≤ i) : i * i ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left i hi]

theorem le_ratioRate {i : ℕ} (hi : 4 ≤ i) : i ≤ ratioRate i := by
  have hp : 0 < i := by omega
  rw [ratioRate_eq hp, Nat.le_div_iff_mul_le hp]
  exact square_le_two_pow hi

theorem ratioRate_succ_le (i : ℕ) : ratioRate (i + 1) ≤ 2 * ratioRate i := by
  by_cases hi : 4 ≤ i
  · have hp : 0 < i := by omega
    have hq := le_ratioRate hi
    rw [ratioRate_eq hp] at hq
    rw [ratioRate_eq hp, ratioRate_eq (Nat.succ_pos i)]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i)
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [pow_succ]
    -- The new denominator absorbs the remainder, which is smaller than the quotient.
    nlinarith [Nat.div_add_mod (2 ^ i) i, Nat.mod_lt (2 ^ i) hp]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem slowRate_pos (i : ℕ) : 0 < slowRate i := by
  unfold slowRate
  positivity

theorem slowRate_monotone : Monotone slowRate := by
  intro i j hij
  unfold slowRate
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slowRate_succ_le (i : ℕ) : slowRate (i + 1) ≤ 2 * slowRate i := by
  unfold slowRate
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tendsto_slowRate : Tendsto slowRate atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [eventually_ge_atTop (2 * m)] with i hi
  unfold slowRate
  exact (show m ≤ i / 2 by omega).trans Nat.lt_two_pow_self.le

private theorem mul_slowRate_le_of_half {c i : ℕ} (hi : 0 < i)
    (h : c * i ≤ 2 ^ ((i + 1) / 2)) : c * slowRate i ≤ ratioRate i := by
  rw [ratioRate_eq hi, Nat.le_div_iff_mul_le hi, slowRate, mul_comm c, mul_assoc]
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  rw [← pow_add, show i / 2 + (i + 1) / 2 = i by omega]

private theorem twice_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  cases m with
  | zero => decide
  | succ m =>
    rw [pow_succ]
    have h : m < 2 ^ m := Nat.lt_two_pow_self
    omega

theorem slowRate_le_ratioRate (i : ℕ) : slowRate i ≤ ratioRate i := by
  by_cases hi : i = 0
  · subst i
    decide
  have h : 1 * i ≤ 2 ^ ((i + 1) / 2) :=
    (show 1 * i ≤ 2 * ((i + 1) / 2) by omega).trans (twice_le_two_pow _)
  simpa only [one_mul] using mul_slowRate_le_of_half (Nat.pos_of_ne_zero hi) h

theorem ratioRate_pos (i : ℕ) : 0 < ratioRate i :=
  (slowRate_pos i).trans_le (slowRate_le_ratioRate i)

theorem tendsto_ratioRate : Tendsto ratioRate atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [tendsto_slowRate.eventually (eventually_ge_atTop m)] with i hi
  exact hi.trans (slowRate_le_ratioRate i)

/-- An explicit threshold for any constant factor of separation. -/
theorem mul_slowRate_le_ratioRate {c i : ℕ} (hi : max 8 (4 * c) ≤ i) :
    c * slowRate i ≤ ratioRate i := by
  apply mul_slowRate_le_of_half (by omega)
  let m := (i + 1) / 2
  have hm : 4 ≤ m := by omega
  calc
    c * i ≤ c * (2 * m) := Nat.mul_le_mul_left _ (by omega)
    _ = (2 * c) * m := by rw [mul_comm 2 c, mul_assoc]
    _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
    _ ≤ 2 ^ m := square_le_two_pow hm

theorem eventually_mul_slowRate_le_ratioRate (c : ℕ) :
    ∀ᶠ i in atTop, c * slowRate i ≤ ratioRate i := by
  filter_upwards [eventually_ge_atTop (max 8 (4 * c))] with i hi
  exact mul_slowRate_le_ratioRate hi

theorem tendsto_slowRate_div_ratioRate :
    Tendsto (fun i ↦ (slowRate i : ℝ) / (ratioRate i : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun ε hε ↦ ?_⟩
  · exact Eventually.of_forall fun i ↦ hb.trans_le (by positivity)
  obtain ⟨c, hc⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_mul_slowRate_le_ratioRate (c + 1)] with i hi
  have hp : (0 : ℝ) < ratioRate i := by exact_mod_cast ratioRate_pos i
  refine lt_of_le_of_lt ?_ hc
  rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
  exact_mod_cast hi

end Jet
