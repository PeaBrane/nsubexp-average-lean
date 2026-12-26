import Shared.Complexity.Definitions.CircuitClasses

namespace Delay

/-- Project the NC¹ bounds at the padded length to the original length. -/
theorem project_bound {m k c : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hc : 2 * c ≤ k) :
    m < m ^ k ∧ (m ^ k) ^ c ≤ m ^ (k * k) ∧
      c * Nat.log2 (m ^ k) ^ 1 ≤ (k * k) * Nat.log2 m ^ 1 := by
  have mpos : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one] using Nat.pow_lt_pow_right (show 1 < m by omega) (show 1 < k by omega)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right mpos (Nat.mul_le_mul_left k (by omega))
  · simp only [pow_one, Nat.log2_eq_log_two]
    have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two (by simpa using hm)
    -- The single lost bit from rounding the logarithm costs at most a factor of two.
    have upper : Nat.log 2 (m ^ k) ≤ (Nat.log 2 m + 1) * k := by
      by_contra! h
      apply (Nat.pow_lt_pow_right (show 1 < (2 : ℕ) by decide) h).not_ge
      rw [pow_mul]
      exact (Nat.pow_log_le_self 2 (x := m ^ k) (by positivity)).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two m).le k)
    calc
      c * Nat.log 2 (m ^ k) ≤ c * (2 * Nat.log 2 m * k) :=
        Nat.mul_le_mul_left c (upper.trans (Nat.mul_le_mul_right k (by omega)))
      _ = (2 * c) * k * Nat.log 2 m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k hc)

theorem in_size_mono {m s s' d d' : ℕ} {f : (Fin m → Bool) → Bool}
    (h : Complexity.InSizeDepth .binary f s d) (hs : s ≤ s') (hd : d ≤ d') :
    Complexity.InSizeDepth .binary f s' d' := by
  obtain ⟨C, gates, hsize, ⟨level, ordered⟩, computes⟩ := h
  refine ⟨C, gates, hsize.trans hs, ?_, computes⟩
  refine ⟨fun j ↦ ⟨(level j).val, lt_of_lt_of_le (level j).isLt hd⟩, ?_⟩
  intro j a i hij
  exact ordered j a i hij

end Delay
