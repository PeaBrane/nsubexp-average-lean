import Jet.RecordDecision

namespace Jet
open Filter Complexity

/-- One uniformly computed growing depth multiplier, on one infinite set.
The clock is effective on every input. Membership in I need not be efficient. -/
theorem growing_minimum :
    ∃ (W : Tester) (t : ℕ → ℕ) (I : Set ℕ), PTime enc t ∧ Tendsto t atTop atTop ∧
      (∀ h, t h ≤ Nat.log 2 (Nat.log 2 h)) ∧ I.Infinite ∧
      (∀ h ∈ I, W.hard h ((t h) ^ 4 * logSize h)) ∧
      ∀ K : ℕ, ∀ᶠ h in atTop, h ∈ I →
        W.hard h (depthCap h (t h) + K * (sampleBits h (t h) + logSize h)) := by
  obtain ⟨W,rich⟩ := frequent_records
  obtain ⟨t,poly,grow,cap,past⟩ := slow_clock (R := W.record) (decide_records W) rich
  refine ⟨W,t,{h | W.record h (t h)},poly,grow,cap,?_,fun _ h => h,?_⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨b,hb⟩
    obtain ⟨h,le,ok⟩ := first_record rich past (b+1)
    exact Nat.not_succ_le_self b (le.trans (hb (show h ∈ {i | W.record i (t i)} from ok)))
  intro K
  filter_upwards [grow.eventually (scale_room K)] with h hh
  exact fun good => Tester.lower good (hh h)

end Jet
