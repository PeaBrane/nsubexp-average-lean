import Jet.RecordDecision
import Jet.SlowClock
import Jet.Timing
import Jet.CorrelationTransfer

/-! A conditional transfer from the finite selector to one average-case hard language.
The selector must supply a uniform verifier, sound for arbitrary running times,
and the two concrete finite correlation alternatives. -/
namespace Jet

open Filter Complexity

def fitsLength (t : ℕ → ℕ) (n h : ℕ) : Prop := 2 ^ baseBits h (t h) ≤ n

theorem fits_slow {t : ℕ → ℕ} (grow : Tendsto t atTop atTop) : Delay.slow (fitsLength t) := by
  intro i
  obtain ⟨H,hH⟩ := eventually_atTop.mp (grow.eventually (base_room i))
  filter_upwards [eventually_ge_atTop (H ^ i)] with n hn
  intro h ok
  rcases le_total H h with ge | le
  · exact (hH h ge h).trans ok
  · exact (Nat.pow_le_pow_left le i).trans hn

/-- No time bound is needed for rejecting computations. -/
def UniformVerifier (t : ℕ → ℕ) (L : Lang) : Prop :=
  ∃ (V : TuringMachine) (a b : ℕ),
    (∀ z w : List Bool, ∀ s : ℕ, V.Outputs (encode (z, w)) [true] s → z ∈ L) ∧
    ∀ z : List Bool, z ∈ L → ∃ h, fitsLength t z.length h ∧
      ∃ w : List Bool, w.length ≤ (z.length + 2 ^ (h ^ a) + 2) ^ b ∧
        V.Outputs (encode (z, w)) [true] ((z.length + 2 ^ (h ^ a) + 2) ^ b)

theorem UniformVerifier.member {t : ℕ → ℕ} {L : Lang} (hv : UniformVerifier t L)
    (grow : Tendsto t atTop atTop) : L ∈ Delay.NSUBEXP := by
  obtain ⟨V,a,b,sound,complete⟩ := hv
  exact nsubexp_of_slow (fits_slow grow) sound complete

/-- A common, weakened form of either finite branch. K absorbs absolute
constants in the length, depth and correlation estimates. -/
def AtBudget (L : Lang) (n bits budget K : ℕ) : Prop :=
  logSize n ≤ K * bits ∧
  ∀ f : (Fin n → Bool) → Bool, Easy f (budget / K) →
    correlation (slice L n) (binaryPredictor f) ≤ 1 / (2:ℝ) ^ (budget / K)

theorem AtBudget.transfer {L : Lang} {n bits budget K a : ℕ} (bound : AtBudget L n bits budget K)
    (hn : 0 < n) (hk : 0 < K) (room : K * (2 * a + 1) * (K * bits) ≤ budget) :
    DepthCorrelationBound L n (a * Real.logb 2 n) (1 / (n:ℝ) ^ a) := by
  have enough : 2 * (a * logSize n) + 1 ≤ budget / K := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    have pos : 1 ≤ logSize n := Nat.succ_pos _
    have cost : 2 * (a * logSize n) + 1 ≤ (2 * a + 1) * logSize n := by
      rw [add_mul,one_mul,mul_assoc]
      omega
    calc
      _ ≤ ((2 * a + 1) * (K * bits)) * K :=
        Nat.mul_le_mul_right K (cost.trans (Nat.mul_le_mul_left _ bound.1))
      _ = K * (2 * a + 1) * (K * bits) := by rw [mul_comm _ K, mul_assoc]
      _ ≤ budget := room
  have e : a * logSize n ≤ budget / K := by omega
  refine correlation_transfer hn (D := a * logSize n) le_rfl e (depthCorrelationBound_of_easy ?_)
  rintro f ⟨C,low,val⟩
  exact bound.2 f ⟨C,low.trans enough,val⟩

/-- The even length has a short bit length and the odd lengths have
a larger depth allowance. Neither branch gets a choice of exponent. -/
def FiniteSelection (W : Tester) (t : ℕ → ℕ) (L : Lang) (K : ℕ) : Prop :=
  ∀ h, K ≤ h → K ≤ t h →
    W.hard h (depthCap h (t h) + K * (sampleBits h (t h) + logSize h)) →
    ∃ n, h ≤ n ∧ (AtBudget L n (baseBits h (t h)) (sampleBits h (t h)) K ∨
      AtBudget L n (sampleBits h (t h)) (depthCap h (t h)) K)

theorem common_lengths {W : Tester} {t : ℕ → ℕ} {L : Lang} {K : ℕ}
    (rich : W.frequentlyHard) (seen : W.past t) (grow : Tendsto t atTop atTop)
    (hk : 0 < K) (sel : FiniteSelection W t L K) : AverageCaseHard L := by
  choose h big fast hard using fun k => at_records rich seen grow K (K+k)
  choose n long bound using fun k => sel (h k) ((Nat.le_add_right K k).trans (big k))
    ((Nat.le_add_right K k).trans (fast k)) (hard k)
  refine ⟨Set.range n, ?_, ?_⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨b,hb⟩
    have le := (big (b+1)).trans ((long (b+1)).trans (hb (Set.mem_range_self (b+1))))
    omega
  intro a _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (budget_room K (K * (2 * a + 1)))
  obtain ⟨B,hB⟩ := ((Set.finite_Iio N).image n).bddAbove
  filter_upwards [eventually_gt_atTop B] with m hm
  rintro ⟨k,rfl⟩
  have large : N ≤ k := le_of_not_gt fun lt => hm.not_ge (hB ⟨k,lt,rfl⟩)
  have ht : N ≤ t (h k) := large.trans ((Nat.le_add_left k K).trans (fast k))
  obtain ⟨even,odd⟩ := hN _ ht (h k)
  rcases bound k with he | ho
  · exact he.transfer (Nat.zero_le _ |>.trans_lt hm) hk even
  · exact ho.transfer (Nat.zero_le _ |>.trans_lt hm) hk odd

/-- The remaining input is a uniform finite selector.
No modulus for the fixed-multiplier witness theorem is required. -/
theorem qualitative_of_selector
    (selector : ∀ (W : Tester) (t : ℕ → ℕ), PTime enc t → Tendsto t atTop atTop →
      (∀ h, t h ≤ Nat.log 2 (Nat.log 2 h)) → ∃ (L : Lang) (K : ℕ), 0 < K ∧ UniformVerifier t L ∧
        FiniteSelection W t L K) :
    ∃ L ∈ Delay.NSUBEXP, AverageCaseHard L := by
  obtain ⟨W,rich⟩ := frequent_records
  obtain ⟨t,poly,grow,cap,past⟩ := slow_clock (R := W.record) (decide_records W) rich
  obtain ⟨L,K,hk,machine,select⟩ := selector W t poly grow cap
  exact ⟨L,machine.member grow,common_lengths rich past grow hk select⟩

end Jet
