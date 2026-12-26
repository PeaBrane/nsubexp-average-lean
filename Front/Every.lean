import Front.Uniform
import Front.Shallow

namespace Front

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Logic.PL Filter

open Cslib SumsOfProducts

/-- The large-length threshold precedes the choice of function. In particular
one threshold works for a polynomial number of different functions at width p. -/
theorem every_small_passes (h : Collapse) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∀ᶠ p : ℕ in atTop, ∀ f : BooleanFunction p,
      complexity Boolean.interpretation (single f) ≤ s p →
        passesTest (fun z : Fin p → 𝔽₂ =>
          if f (fun i => decide (z i = 1)) then (1 : 𝔽₂) else 0) := by
  obtain ⟨d, hd⟩ := uniform_depth h s hs
  filter_upwards [shallow_passes (2 * (d : ℝ)), eventually_ge_atTop 2] with p hp large
  intro f small
  obtain ⟨C, hC, hdepth⟩ := hd p f small
  have ev : (fun y => C.eval Boolean.interpretation y 0) = f := by
    funext y
    exact congrFun (hC y) 0
  have low := witness_hasDepth C (fun i => i) hdepth le_rfl large
  have low' : HasDepth (fun z : Fin p → 𝔽₂ =>
       if (fun y => C.eval Boolean.interpretation y 0) (fun i => decide (z i = 1))
       then (1 : 𝔽₂) else 0) ((2 * d : ℝ) * Real.logb 2 p) := low
  rw [ev] at low'
  exact hp _ low'

end Front
