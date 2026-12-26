import Jet.Seed
import Jet.UniversalTable
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-! Uniform size bounds for the capped schedule and the field encodings. -/

namespace Jet.Chain
open Filter Cslib.Complexity.DepthPreservingBFNW.Internal

private theorem eventually_logSize_pow (A k : ℕ) :
    ∀ᶠ h : ℕ in atTop, A * logSize h ^ k ≤ h := by
  have grow := (Nat.tendsto_log_atTop Nat.one_lt_two).eventually
    (Nat.eventually_mul_add_one_pow_le_pow A k Nat.one_lt_two)
  filter_upwards [grow, eventually_ge_atTop (1 : ℕ)] with h bound pos
  exact bound.trans (Nat.pow_log_le_self 2 (by omega : h ≠ 0))

private theorem cap_logSize {h t : ℕ} (cap : t ≤ Nat.log 2 (Nat.log 2 h)) :
    t ≤ logSize h :=
  (cap.trans (Nat.log_le_self 2 (Nat.log 2 h))).trans (Nat.le_succ _)

private theorem sample_polylog {h t : ℕ} (cap : t ≤ Nat.log 2 (Nat.log 2 h)) :
    sampleBits h t ≤ 128 * logSize h ^ 3 := by
  have ht := cap_logSize cap
  calc
    sampleBits h t ≤ logSize h * (128 * logSize h * logSize h) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 ht))
    _ = _ := by ring

theorem eventually_sampleBits_mul_le (C : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ t, t ≤ Nat.log 2 (Nat.log 2 h) → C * sampleBits h t ≤ h := by
  filter_upwards [eventually_logSize_pow (C * 128) 3] with h room
  intro t cap
  rw [Nat.mul_assoc] at room
  exact (Nat.mul_le_mul_left C (sample_polylog cap)).trans room

theorem eventually_depthCap_le :
    ∀ᶠ h : ℕ in atTop, ∀ t, t ≤ Nat.log 2 (Nat.log 2 h) → depthCap h t ≤ h := by
  filter_upwards [eventually_logSize_pow 128 4] with h room
  intro t cap
  calc
    depthCap h t ≤ logSize h * (128 * logSize h ^ 3) :=
      Nat.mul_le_mul (cap_logSize cap) (sample_polylog cap)
    _ = 128 * logSize h ^ 4 := by ring
    _ ≤ h := room

theorem eventually_bits_le (W : Tester) :
    ∀ᶠ h : ℕ in atTop, W.bits h ≤ 2 * h := by
  filter_upwards [Nat.eventually_add_mul_log_add_le 0 W.c 2 Nat.one_lt_two] with h small
  unfold Tester.bits
  omega

theorem eventually_field_log_le (c : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ t, t ≤ Nat.log 2 (Nat.log 2 h) →
      ∀ m ≤ 2 ^ (c * sampleBits h t), logSize (m * fieldWidth c (sampleBits h t)) ≤ h := by
  filter_upwards [eventually_sampleBits_mul_le (4 * c), eventually_ge_atTop (20 : ℕ)]
    with h room big
  intro t cap m hm
  have hb := room t cap
  rw [Nat.mul_assoc] at hb
  have hp : m * fieldWidth c (sampleBits h t) ≤
      2 ^ (c * sampleBits h t + fieldWidth c (sampleBits h t)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hm Nat.lt_two_pow_self.le
  have hl := Nat.log_mono_right (b := 2) hp
  rw [Nat.log_pow Nat.one_lt_two] at hl
  unfold logSize
  unfold fieldWidth at hl ⊢
  omega

/-- One threshold works for every permitted schedule value and every suffix. -/
theorem size_cap (W : Tester) (c : ℕ) :
    ∃ N, ∀ h ≥ N, ∀ t, t ≤ Nat.log 2 (Nat.log 2 h) →
      W.bits h ≤ 2 * h ∧ ∀ m ≤ 2 ^ (c * sampleBits h t),
        bfnwSeed (W.bits h) (m * fieldWidth c (sampleBits h t)) ≤ h ^ 55 := by
  obtain ⟨N, large⟩ := eventually_atTop.mp
    ((eventually_bits_le W).and ((eventually_field_log_le c).and eventually_bfnwSeed_le))
  refine ⟨N, ?_⟩
  intro h hh t cap
  obtain ⟨bits, lengths, seed⟩ := large h hh
  exact ⟨bits, fun m hm ↦ seed _ _ bits (lengths t cap m hm)⟩

end Jet.Chain
