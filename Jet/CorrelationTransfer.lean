import Jet.Correlation
import Jet.Trace
import Front.Small
import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm

/-! # From a finite depth and error budget to inverse-polynomial correlation -/

namespace Jet

open Real SumsOfProducts

/-- Use the same upper bound on the bit length for the depth and the error exponent. -/
theorem correlation_transfer {L : Complexity.Lang} {n a D e : ℕ} (hn : 0 < n)
    (hd : a * (Nat.log 2 n + 1) ≤ D) (he : a * (Nat.log 2 n + 1) ≤ e)
    (hb : DepthCorrelationBound L n D (1 / (2 : ℝ) ^ e)) :
    DepthCorrelationBound L n (a * Real.logb 2 n) (1 / (n : ℝ) ^ a) := by
  have upper := (Nat.lt_pow_succ_log_self one_lt_two n).le
  have log_le : Real.logb 2 n ≤ (Nat.log 2 n + 1 : ℕ) :=
    (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast upper)
  have depth : a * Real.logb 2 n ≤ (D : ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr hd)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left log_le (Nat.cast_nonneg _)
  have power : n ^ a ≤ 2 ^ e := by
    refine (Nat.pow_le_pow_left upper a).trans ?_
    rw [← pow_mul, Nat.mul_comm _ a]
    exact Nat.pow_le_pow_right two_pos he
  intro g hg
  refine (hb g (hasDepth_of_mem (hg.mem depth) le_rfl)).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast power)

/-- A Boolean predictor viewed as a function on the same field-valued input cube as `slice`. -/
def binaryPredictor {n : ℕ} (f : (Fin n → Bool) → Bool) : BoolFun (Fin n) :=
  fun x ↦ if f (fun i ↦ decide (x i = 1)) then 1 else 0

/-- A bound for De Morgan circuits counting every gate suffices for arbitrary two-input gates. -/
theorem depthCorrelationBound_of_easy {L : Complexity.Lang} {n D : ℕ} {ε : ℝ}
    (bound : ∀ f : (Fin n → Bool) → Bool, Easy f (2 * D + 1) →
      correlation (slice L n) (binaryPredictor f) ≤ ε) :
    DepthCorrelationBound L n D ε := by
  intro g hg
  let f (x : Fin n → Bool) := decide (g (fun i ↦ if x i then 1 else 0) = 1)
  have unpack (z : 𝔽₂) : (if decide (z = 1) then (1 : 𝔽₂) else 0) = z := by
    rcases bit_cases z with rfl | rfl <;> simp
  have rep : binaryPredictor f = g := by
    funext x
    simp only [binaryPredictor, f, unpack]
  have low := Front.formulaDepth_of_ofDepth (f := f) (D := D) (by
    change binaryPredictor f ∈ ofDepth D
    rw [rep]
    exact hg.mem le_rfl)
  obtain ⟨F, computes, hd⟩ :=
    Cslib.Circuits.Boolean.exists_computes_depth_le_formulaDepth_add_one f
  rw [← rep]
  refine bound f ⟨F.toCircuit, F.depth_toCircuit_le.trans (hd.trans (Nat.succ_le_succ low)), ?_⟩
  intro x
  exact (F.eval_toCircuit _ x 0).trans (computes x)

end Jet
