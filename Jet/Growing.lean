import Blocks.Tables

/-! A common growing depth multiplier for the fixed-multiplier theorems.
The choice here need not be effective. It supplies no specific asymptotic rate. -/

namespace Jet

open Filter SumsOfProducts

/-- Diagonalize an eventually true property with a monotone bound valid on the
whole remaining tail, simultaneously at all smaller indices. -/
theorem monotone_tail (P : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ n in atTop, P n i) :
    ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀ᶠ n in atTop, ∀ m ≥ n, ∀ i ≤ d n, P m i := by
  classical
  let Q (n k : ℕ) := ∀ m ≥ n, ∀ i < k, P m i
  have zero (n : ℕ) : Q n 0 := fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim
  have big (k : ℕ) : ∀ᶠ n in atTop, Q n k := by
    induction k with
    | zero => exact Eventually.of_forall zero
    | succ k ih =>
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h k)
      filter_upwards [ih, eventually_ge_atTop N] with n hn hNn
      intro m hm i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hil
      · exact hN m (hNn.trans hm)
      · exact hn m hm i hil
  let t (n : ℕ) := Nat.findGreatest (Q n) n
  have spec (n : ℕ) : Q n (t n) :=
    Nat.findGreatest_spec (P := Q n) (Nat.zero_le n) (zero n)
  have mono : Monotone t := by
    intro n m hnm
    apply Nat.le_findGreatest ((Nat.findGreatest_le n).trans hnm)
    exact fun l hl ↦ spec n l (hnm.trans hl)
  have large : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [big k, eventually_ge_atTop k] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  refine ⟨fun n ↦ t n - 1, fun _ _ hnm ↦ Nat.sub_le_sub_right (mono hnm) _, ?_, ?_⟩
  · refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [large.eventually (eventually_ge_atTop (k+1))] with n hn
    change k ≤ t n - 1
    omega
  filter_upwards [large.eventually (eventually_ge_atTop 1)] with n hn
  intro m hm i hi
  change i ≤ t n - 1 at hi
  exact spec n m hm i (by omega)

/-- Simultaneous disjoint decompositions and protocols for all coordinate fixings. -/
def ProtocolAt (p : ℕ) (d : ℝ) : Prop :=
  ∀ f : BoolFun (Fin p), HasDepth f (d * Real.logb 2 p) →
    passesTest f ∧ ∀ B : Fin (blockCount p) → Set (Fin p), DisjointBlocks B →
      IsDisjointSumOnBlocks B (((blockCount p) ^ 2 : ℕ) : ℝ) f

theorem growing_protocol :
    ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀ᶠ p in atTop, ∀ q ≥ p, ∀ i ≤ d p, ProtocolAt q i := by
  apply monotone_tail (fun n i ↦ ProtocolAt n i)
  intro i
  filter_upwards [shallow_passes i, disjoint_at_scale i] with p hp hq
  exact fun f low ↦ ⟨hp f low, hq f low⟩

theorem hard_on_resisting_lengths {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (W : ∀ h, Set (BoolFun (Fin (p h))))
    (resists : ¬ (∀ᶠ h in atTop, (W h).Nonempty → ∃ w ∈ W h, passesTest w))
    {D : ℕ → ℝ} (prot : ∀ᶠ n in atTop, ProtocolAt n (D n)) :
    ∃ᶠ h in atTop, (W h).Nonempty ∧
      ∀ w ∈ W h, ¬HasDepth w (D (p h) * Real.logb 2 (p h)) := by
  classical
  intro easy
  apply resists
  filter_upwards [easy, hp.eventually prot] with h hh ht
  intro ne
  by_contra fail
  exact hh ⟨ne, fun w hw low ↦ fail ⟨w, hw, (ht w low).1⟩⟩

/-- One choice works for all address schedules and all resisting families. -/
theorem growing_table_hardness :
    ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀ (p : ℕ → ℕ), Tendsto p atTop atTop →
      ∀ (W : ∀ h, Set (BoolFun (Fin (p h)))),
      ¬ (∀ᶠ h in atTop, (W h).Nonempty → ∃ w ∈ W h, passesTest w) →
      ∃ᶠ h in atTop, (W h).Nonempty ∧
        ∀ w ∈ W h, ¬HasDepth w ((d (p h) : ℝ) * Real.logb 2 (p h)) := by
  obtain ⟨d, hd, htop, hprot⟩ := growing_protocol
  refine ⟨d, hd, htop, fun p hp W hr ↦
    hard_on_resisting_lengths hp W hr (D := fun n ↦ d n) ?_⟩
  filter_upwards [hprot] with n hn
  exact hn n le_rfl (d n) le_rfl

end Jet
