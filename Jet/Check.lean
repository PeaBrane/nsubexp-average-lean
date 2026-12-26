import Jet.LocalDepth

/-! Depth accounting for the finite verifier. -/
namespace Jet.Chain
open Cslib

def bitsCost (w : ℕ) := 69 * (3 * w) + 75

def allCost (n : ℕ) := 2 + 23 * Nat.clog 2 (n + 2)

def Checks {n : ℕ} (P : BitString n → Prop) (d : ℕ) : Prop :=
  ∃ f : BooleanFunction n, Easy f d ∧ ∀ x, f x = true ↔ P x

theorem Checks.mono {n d e : ℕ} {P : BitString n → Prop} (h : Checks P d) (le : d ≤ e) :
    Checks P e := by
  obtain ⟨f,low,ok⟩ := h
  exact ⟨f,low.mono le,ok⟩

end Jet.Chain
