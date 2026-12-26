import Jet.Tower
import Front.Shallow

/-! The leaf-count formulation for all full-binary-basis formulas.
Balancing changes the exponent sent to the depth theorem. It does not
change the language or remove any lengths from the common set. -/
namespace Jet
open Filter Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SemiCircuit

def FormulaHardOn (L : Complexity.Lang) (I : Set ℕ) : Prop :=
  I.Infinite ∧ ∀ a : ℕ, 0 < a → ∀ᶠ n : ℕ in atTop, n ∈ I →
    ∀ F : Formula (fullSignature 2 Bool) n, F.leafSize ≤ n ^ a →
      correlation (slice L n) (binaryPredictor (F.eval fullInterpretation)) ≤ 1 / (n:ℝ) ^ a

private theorem balanced {n a : ℕ} (hn : 2 ≤ n) (f : (Fin n → Bool) → Bool)
    (size : b2FormulaSize f ≤ n ^ a) :
    SumsOfProducts.HasDepth (binaryPredictor f)
      (((2 * (8 * a + 1) : ℕ) : ℝ) * Real.logb 2 n) := by
  have hclog : Nat.clog 2 (b2FormulaSize f) ≤ a * logSize n := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm a, pow_mul]
    exact size.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le a)
  have bound := (b2FormulaDepth_le_four_mul_clog_b2FormulaSize f).trans
    (Nat.mul_le_mul_left 4 hclog)
  have low := (formulaDepth_le_two_mul_b2FormulaDepth f).trans (Nat.mul_le_mul_left 2 bound)
  obtain ⟨G, computes, depth⟩ := exists_computes_depth_le_formulaDepth_add_one f
  have small : G.toCircuit.depth ≤ (8 * a + 1) * logSize n := by
    refine G.depth_toCircuit_le.trans (depth.trans ?_)
    have pos : 1 ≤ logSize n := Nat.succ_pos _
    rw [add_mul, one_mul, mul_assoc]
    omega
  have h := Front.witness_hasDepth G.toCircuit id small le_rfl hn
  have eq : (fun x => G.toCircuit.eval interpretation x 0) = f :=
    funext fun x => (G.eval_toCircuit _ x 0).trans (computes x)
  have eval (x) : G.toCircuit.eval interpretation x 0 = f x := congrFun eq x
  simp only [id_eq, eval] at h
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact h

theorem AverageCaseHardOn.formulas {L : Complexity.Lang} {I : Set ℕ}
    (hard : AverageCaseHardOn L I) : FormulaHardOn L I := by
  refine ⟨hard.1, ?_⟩
  intro a _
  let b := 2 * (8 * a + 1)
  filter_upwards [hard.2 b (by unfold b; omega), eventually_ge_atTop 2] with n good hn
  intro hi F small
  have size : b2FormulaSize (F.eval fullInterpretation) ≤ n ^ a :=
    (b2FormulaSize_le (F := F) (fun _ => rfl)).trans small
  refine (good hi _ (balanced hn _ size)).trans ?_
  have one : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one (show a ≤ b by unfold b; omega))

/-- One set of lengths for both formulations, conditional on the finite construction. -/
theorem formulas_of_towers (build : TowerConstruction) :
    ∃ L ∈ Delay.NSUBEXP, ∃ I : Set ℕ, AverageCaseHardOn L I ∧ FormulaHardOn L I := by
  obtain ⟨L,sub,I,hard⟩ := qualitative_of_towers build
  exact ⟨L,sub,I,hard,hard.formulas⟩

end Jet
