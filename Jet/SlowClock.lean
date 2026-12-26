import Blocks.Report
import Blocks.GuardTime

/-! A polynomial-time clock built from a total reporter of earlier successes.
The reporting machine itself may take arbitrarily long to return a bit. -/

namespace Jet

open Complexity Filter

private def reported (M : TuringMachine) (h k : ℕ) : Prop :=
  k = 0 ∨ ∃ i < h, k ≤ i ∧ Delay.seen M h i k

private theorem reported_pdec {ι : Type} {e : ι → Tree} {h k : ι → ℕ} (M : TuringMachine)
    (hh : PTime e h) (hk : PTime e k) :
    PDec e (fun u => reported M (h u) (k u)) := by
  unfold reported
  refine (PDec.eq hk (.const 0)).or ?_
  refine PDec.bexLT (p := fun u i => k u ≤ i ∧ Delay.seen M (h u) i (k u)) hh ?_
  have hi : PTime (ext e fun _ => ℕ) (fun x => x.2) := PTime.var
  exact (PDec.leNat hk.weaken hi).and
    (M.pdec_outputs (hi.pair hk.weaken).encode (.const [true]) hh.weaken)

/-- Each positive clock reading has a genuine report at a strictly earlier index.
For a fixed k, one successful computation eventually fits both search bounds. -/
theorem slow_clock {R : ℕ → ℕ → Prop}
    (hdec : CDec enc (fun p : ℕ × ℕ => R p.1 p.2))
    (hr : ∀ k, ∃ i, k ≤ i ∧ R i k) :
    ∃ t : ℕ → ℕ, PTime enc t ∧ Tendsto t atTop atTop ∧
      (∀ h, t h ≤ Nat.log 2 (Nat.log 2 h)) ∧
      ∀ h, 0 < t h → ∃ i, t h ≤ i ∧ i < h ∧ R i (t h) := by
  classical
  obtain ⟨M, spec⟩ := Delay.raw_report hdec
  let cap (h : ℕ) := Nat.log 2 (Nat.log 2 h)
  let t (h : ℕ) := Nat.findGreatest (reported M h) (cap h)
  have bound (h : ℕ) : t h ≤ cap h := Nat.findGreatest_le _
  have valid (h : ℕ) : reported M h (t h) :=
    Nat.findGreatest_spec (P := reported M h) (Nat.zero_le (cap h)) (Or.inl rfl)
  refine ⟨t, ?_, ?_, bound, ?_⟩
  · have hh : PTime enc (fun h : ℕ => h) := .self
    have hc : PTime enc cap := (PTime.const 2).log ((PTime.const 2).log hh)
    refine PTime.natRecurrence (σ := fun h i => Nat.findGreatest (reported M h) i)
      (f := fun h i old => if reported M h (i + 1) then i + 1 else old)
      (fun _ i _ => Nat.findGreatest_succ i) hc (.const 0) ?_ hc.pbound
      (fun h i hi => (Nat.findGreatest_le (P := reported M h) i).trans hi)
    have hi : PTime (ext (ext (enc : ℕ → Tree) fun _ => ℕ) fun _ => ℕ)
        (fun p => p.1.2) := PTime.var.weaken
    exact PTime.ite (reported_pdec M hh.weaken.weaken hi.succ) hi.succ .var
  · refine tendsto_atTop.2 fun k => ?_
    obtain ⟨i, hki, yes⟩ := hr k
    obtain ⟨s, hs⟩ := (spec i k).mp yes
    filter_upwards [eventually_ge_atTop (i + 1), eventually_ge_atTop s,
      eventually_ge_atTop (2 ^ (2 ^ k) : ℕ)] with h hi ht hl
    have hk : k ≤ cap h := Nat.le_log_of_pow_le one_lt_two
      (Nat.le_log_of_pow_le one_lt_two hl)
    exact Nat.le_findGreatest (P := reported M h) hk
      (Or.inr ⟨i, hi, hki, Delay.outputs_mono hs ht⟩)
  · intro h pos
    rcases valid h with hz | ⟨i, hi, hki, yes⟩
    · exact (pos.ne' hz).elim
    exact ⟨i, hki, hi, (spec i (t h)).mpr ⟨h, yes⟩⟩

end Jet
