import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-! Bit lengths and depth budgets for the qualitative witness construction. -/

namespace Jet

open Filter

def logSize (h : ℕ) := Nat.log 2 h + 1

def baseBits (h t : ℕ) := 128 * t * logSize h

def sampleBits (h t : ℕ) := t * baseBits h t

def depthCap (h t : ℕ) := t * sampleBits h t

/-- The reconstruction overhead fits in the witness hardness bound uniformly in the length. -/
theorem scale_room (K : ℕ) :
    ∀ᶠ t in atTop, ∀ h : ℕ,
      depthCap h t + K * (sampleBits h t + logSize h) ≤ t ^ 4 * logSize h := by
  refine (eventually_ge_atTop (128 + 129 * K)).mono ?_
  intro t ht h
  have ht₁ : 1 ≤ t := by omega
  have h₂ : t ^ 2 ≤ t ^ 3 := Nat.pow_le_pow_right ht₁ (by decide)
  have h₃ : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht₁
  have hcost : 128 * t ^ 2 + 1 ≤ 129 * t ^ 3 := by omega
  calc
    _ = (128 * t ^ 3 + K * (128 * t ^ 2 + 1)) * logSize h := by
      unfold depthCap sampleBits baseBits
      ring
    _ ≤ (128 * t ^ 3 + K * (129 * t ^ 3)) * logSize h :=
      Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_left K hcost))
    _ = (128 + 129 * K) * t ^ 3 * logSize h := by ring
    _ ≤ t * t ^ 3 * logSize h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    _ = t ^ 4 * logSize h := by ring

/-- Both successive budgets absorb every fixed multiplier. -/
theorem budget_room (K c : ℕ) :
    ∀ᶠ t in atTop, ∀ h : ℕ,
      c * (K * baseBits h t) ≤ sampleBits h t ∧ c * (K * sampleBits h t) ≤ depthCap h t := by
  refine (eventually_ge_atTop (c * K)).mono ?_
  intro t ht h
  rw [← mul_assoc c K, ← mul_assoc c K]
  exact ⟨Nat.mul_le_mul_right _ ht, Nat.mul_le_mul_right _ ht⟩

/-- The base length suffices to index any fixed polynomial number of choices. -/
theorem base_room (r : ℕ) : ∀ᶠ t in atTop, ∀ h : ℕ, h ^ r ≤ 2 ^ baseBits h t := by
  refine (eventually_ge_atTop r).mono ?_
  intro t ht h
  have hlog : h ≤ 2 ^ logSize h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  refine (Nat.pow_le_pow_left hlog r).trans ?_
  rw [← pow_mul, mul_comm (logSize h) r]
  have hr : r ≤ 128 * t := by omega
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (logSize h) hr)

end Jet
