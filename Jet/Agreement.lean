import Jet.CorrelationTransfer
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Unfolding

/-! # Turning absolute correlation into a circuit with positive agreement bias -/

namespace Jet

open Cslib Cslib.Circuits Finset SumsOfProducts
open scoped BigOperators

private noncomputable def signedAgreement {n : ℕ} (f g : BooleanFunction n) : ℝ :=
  𝔼 x : Fin n → Bool, if g x = f x then (1 : ℝ) else -1

private theorem correlation_eq_abs_signedAgreement {n : ℕ} (f g : BooleanFunction n) :
    correlation (binaryPredictor f) (binaryPredictor g) = |signedAgreement f g| := by
  let e : (Fin n → 𝔽₂) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ decide (x i = 1)
      invFun := fun x i ↦ if x i then 1 else 0
      left_inv := by
        intro x
        funext i
        rcases bit_cases (x i) with h | h <;> simp [h]
      right_inv := by
        intro x
        funext i
        change decide ((if x i then (1 : 𝔽₂) else 0) = 1) = x i
        cases x i <;> simp }
  unfold correlation signedAgreement
  apply congrArg abs
  refine Fintype.expect_equiv e _ _ fun x ↦ ?_
  change (if (if f (e x) then (1 : 𝔽₂) else 0) = (if g (e x) then 1 else 0)
    then (1 : ℝ) else -1) = (if g (e x) = f (e x) then 1 else -1)
  cases f (e x) <;> cases g (e x) <;> simp

private theorem signedAgreement_not {n : ℕ} (f g : BooleanFunction n) :
    signedAgreement f (fun x ↦ !g x) = -signedAgreement f g := by
  unfold signedAgreement
  rw [← Finset.expect_neg_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  change (if (!g x) = f x then (1 : ℝ) else -1) = -(if g x = f x then 1 else -1)
  cases g x <;> cases f x <;> simp

private theorem signedAgreement_eq {n : ℕ} (f g : BooleanFunction n) :
    signedAgreement f g = 2 * ((#{x | g x = f x} : ℝ) / 2 ^ n) - 1 := by
  calc
    signedAgreement f g = 𝔼 x : Fin n → Bool,
        (2 * (if g x = f x then (1 : ℝ) else 0) - 1) := by
      unfold signedAgreement
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      by_cases h : g x = f x <;> norm_num [h]
    _ = _ := by
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_boole,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp

private theorem easy_negated {n d : ℕ} {g : BooleanFunction n} (easy : Easy g d) :
    Easy (fun x ↦ !g x) (d + 1) := by
  obtain ⟨C, hd, he⟩ := easy
  refine ⟨(C.toFormula 0).not.toCircuit, (Formula.depth_toCircuit_le _).trans ?_, fun x ↦ ?_⟩
  · rw [Formula.depth_not]
    exact Nat.succ_le_succ ((C.depth_toFormula_le 0).trans hd)
  · rw [Formula.eval_toCircuit, Formula.eval_not, Circuit.eval_toFormula, he]

/-- Choose the better of a predictor and its complement, spending at most one gate of depth. -/
theorem agreement_of_correlation {n d m : ℕ} (hm : 1 ≤ m) {f g : BooleanFunction n}
    (easy : Easy g d) (gap : 1 / (m : ℝ) < correlation (binaryPredictor f) (binaryPredictor g)) :
    ∃ C : Circuit Boolean.signature n 1, C.depth ≤ d + 1 ∧
      1 / 2 + (1 / 12 : ℝ) / m ≤ (#{x | C.eval Boolean.interpretation x 0 = f x} : ℝ) / 2 ^ n := by
  rw [correlation_eq_abs_signedAgreement] at gap
  have choose : ∃ p : BooleanFunction n, Easy p (d + 1) ∧ 1 / (m : ℝ) < signedAgreement f p := by
    by_cases h : 0 ≤ signedAgreement f g
    · rw [abs_of_nonneg h] at gap
      obtain ⟨C, hd, he⟩ := easy
      exact ⟨g, ⟨C, hd.trans (Nat.le_succ d), he⟩, gap⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at gap
      exact ⟨_, easy_negated easy, by rw [signedAgreement_not]; exact gap⟩
  obtain ⟨p, ⟨C, hd, he⟩, hp⟩ := choose
  refine ⟨C, hd, ?_⟩
  simp only [he]
  rw [signedAgreement_eq] at hp
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [show (1 / 12 : ℝ) / m = (1 / (m : ℝ)) / 12 by ring]
  linarith only [hp, one_div_pos.mpr hm']

end Jet
