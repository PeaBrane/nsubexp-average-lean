import Blocks.Language

/-!
# Uniform correlation against logarithmic-depth Boolean functions

The language and the infinite set of lengths are fixed before choosing the exponent.
The predictor may change arbitrarily from one length to the next.
-/

noncomputable section

namespace Jet

open Filter SumsOfProducts
open scoped BigOperators

/-- The length-`n` characteristic function in the bit encoding used by `HasDepth`. -/
def slice (L : Complexity.Lang) (n : ℕ) : BoolFun (Fin n) :=
  fun x ↦ if Complexity.atLength L n (fun i ↦ x i = 1) then 1 else 0

/-- Absolute uniform sign correlation, with agreement scored +1 and disagreement −1. -/
def correlation {n : ℕ} (f g : BoolFun (Fin n)) : ℝ :=
  |𝔼 x : Fin n → 𝔽₂, if f x = g x then (1 : ℝ) else -1|

@[simp] theorem correlation_self {n : ℕ} (f : BoolFun (Fin n)) : correlation f f = 1 := by
  simp [correlation]

/-- The uniform bound for all nonuniform predictors of depth at most `D`. -/
def DepthCorrelationBound (L : Complexity.Lang) (n : ℕ) (D ε : ℝ) : Prop :=
  ∀ g : BoolFun (Fin n), HasDepth g D → correlation (slice L n) g ≤ ε

/-- The same lengths work eventually for each positive integer exponent. -/
def AverageCaseHardOn (L : Complexity.Lang) (I : Set ℕ) : Prop :=
  I.Infinite ∧ ∀ a : ℕ, 0 < a → ∀ᶠ n : ℕ in atTop, n ∈ I →
    DepthCorrelationBound L n (a * Real.logb 2 n) (1 / (n : ℝ) ^ a)

/-- Average-case hardness on one common infinite set of lengths. -/
def AverageCaseHard (L : Complexity.Lang) : Prop :=
  ∃ I : Set ℕ, AverageCaseHardOn L I

theorem DepthCorrelationBound.not_hasDepth {L : Complexity.Lang} {n : ℕ} {D ε : ℝ}
    (h : DepthCorrelationBound L n D ε) (hε : ε < 1) : ¬ HasDepth (slice L n) D := by
  intro hd
  exact hε.not_ge (by simpa using h (slice L n) hd)

/-- Unfold the binary circuits of an NC¹ language at one fixed positive depth multiplier. -/
theorem depth_of_mem_nc_one {L : Complexity.Lang} (hL : L ∈ Complexity.NC 1) :
    ∃ a : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, HasDepth (slice L n) (a * Real.logb 2 n) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, Nat.succ_pos c, ?_⟩
  filter_upwards [hc] with n hn
  refine hasDepth_of_mem (ofDepth_of_binary_circuit hn) ?_
  rw [pow_one, Nat.cast_mul, Nat.log2_eq_log_two]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.le_succ c)) (Real.natLog_two_le_logb n)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem AverageCaseHardOn.not_mem_nc_one {L : Complexity.Lang} {I : Set ℕ}
    (h : AverageCaseHardOn L I) : L ∉ Complexity.NC 1 := by
  intro hL
  obtain ⟨a, ha, depth⟩ := depth_of_mem_nc_one hL
  obtain ⟨N, large⟩ := eventually_atTop.mp
    ((depth.and (h.2 a ha)).and (eventually_gt_atTop 1))
  refine h.1 ((Set.finite_Iio N).subset ?_)
  intro n hn
  change n < N
  apply lt_of_not_ge
  intro hN
  obtain ⟨⟨hd, bound⟩, hn'⟩ := large n hN
  have hp : 1 < (n : ℝ) ^ a := one_lt_pow₀ (by exact_mod_cast hn') ha.ne'
  exact (bound hn).not_hasDepth ((div_lt_one (zero_lt_one.trans hp)).mpr hp) hd

theorem AverageCaseHard.not_mem_nc_one {L : Complexity.Lang} (h : AverageCaseHard L) :
    L ∉ Complexity.NC 1 := by
  obtain ⟨I, hI⟩ := h
  exact hI.not_mem_nc_one

end Jet
