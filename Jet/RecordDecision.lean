import Jet.Records
import Jet.DepthSearch
import Jet.TransferBool
import Jet.EncodeInputs
import Jet.SlowClock
import Blocks.DecideH

/-! The earlier records really can be searched. No complexity bound is
imposed on this exhaustive test. Only the outer clock is polynomial time. -/

namespace Jet
open Complexity Filter
open Cslib.MCSP Cslib.Circuits.Boolean

section
variable {ι : Type} {e : ι → Tree} {n s d : ι → ℕ} {w T z : ι → List Bool}

private theorem cdec_pass (hn : CTime e n) (hs : CTime e s) (hd : CTime e d)
    (hw : CTime e w) (hT : CTime e T) (hz : CTime e z) :
    CDec e (fun a => passesAt (n a) (s a) (d a) (w a) (T a) (z a) = true) :=
  cdec_of_boolean (x := fun a => (n a, s a, d a, w a, T a, z a)) passesAt_time
    (ctime_pair (ctime_unary hn) (ctime_pair (ctime_unary hs) (ctime_pair (ctime_unary hd)
      (ctime_pair (ctime_bits hw) (ctime_pair (ctime_bits hT) (ctime_bits hz))))))

private theorem cdec_V (W : Tester) (hn : CTime e n) (hT : CTime e T) :
    CDec e (fun a => W.V (n a, T a) = true) :=
  cdec_of_boolean (x := fun a => (n a, T a)) W.poly (ctime_pair (ctime_unary hn) (ctime_bits hT))

private theorem ctime_length (hn : CTime e n) (hs : CTime e s) :
    CTime e (fun a => certLength (n a) (s a)) := by
  unfold certLength
  computable

-- The computability tactic synthesizes two nested finite-function searches.
set_option maxHeartbeats 1800000 in
theorem cdec_easy (hn : CTime e n) (hd : CTime e d) (hT : CTime e T) :
    CDec e (fun a => Easy (tableFunction (n a) (T a)) (d a)) := by
  classical
  have check : CDec e (fun a =>
      ¬∀ w : Fin (certLength (n a) (2 ^ d a)) → Bool,
        ¬∀ z : Fin (n a) → Bool,
          passesAt (n a) (2 ^ d a) (d a) (List.ofFn w) (T a) (List.ofFn z) = true) := by
    computable [ctime_length, cdec_pass, Delay.ctime_ofFn]
  refine check.congr fun a => ?_
  rw [easy_iff_passes, not_forall]
  simp only [not_not]

-- The same finite searches now sit under a further truth-table quantifier.
set_option maxHeartbeats 2400000 in
private theorem cdec_hard (W : Tester) (hn : CTime e n) (hd : CTime e d)
    (hp : CTime e (fun a => W.bits (n a))) :
    CDec e (fun a => W.hard (n a) (d a)) := by
  classical
  have check : CDec e (fun a =>
      (¬∀ T : Fin (2 ^ W.bits (n a)) → Bool, ¬W.V (n a,List.ofFn T) = true) ∧
      (∀ T : Fin (2 ^ W.bits (n a)) → Bool, W.V (n a,List.ofFn T) = true →
        ¬Easy (tableFunction (W.bits (n a)) (List.ofFn T)) (d a))) := by
    computable [cdec_V, cdec_easy, Delay.ctime_ofFn]
  refine check.congr fun a => ?_
  have tab (T : List Bool) (len : T.length = 2 ^ W.bits (n a)) :
      ∃ f : Fin (2 ^ W.bits (n a)) → Bool, List.ofFn f = T := by
    rw [← len]
    exact ⟨T.get, List.ofFn_get T⟩
  simp only [not_forall, not_not]
  constructor
  · rintro ⟨⟨T,len,yes⟩,all⟩
    obtain ⟨f,eq⟩ := tab T len
    exact ⟨⟨f, by rw [eq]; exact yes⟩, fun g hg => all _ ⟨List.length_ofFn,hg⟩⟩
  · rintro ⟨⟨f,yes⟩,all⟩
    refine ⟨⟨_,List.length_ofFn,yes⟩, ?_⟩
    rintro T ⟨len,ok⟩
    obtain ⟨g,rfl⟩ := tab T len
    exact all g ok

end

theorem decide_records (W : Tester) :
    CDec enc (fun p : ℕ × ℕ => W.record p.1 p.2) := by
  have hp : PTime enc (fun p : ℕ × ℕ => W.bits p.1) := by
    unfold Tester.bits
    ptime
  have hd : PTime enc (fun p : ℕ × ℕ => p.2 ^ 4 * logSize p.1) := by
    unfold logSize
    ptime
  have hn : PTime enc (fun p : ℕ × ℕ => p.1) := by ptime
  exact cdec_hard W hn.ctime hd.ctime hp.ctime

/-- An unconditional effective schedule for the all-accepting-witness bound. -/
theorem effective_records :
    ∃ (W : Tester) (t : ℕ → ℕ), PTime enc t ∧ Tendsto t atTop atTop ∧
      (∀ h, t h ≤ Nat.log 2 (Nat.log 2 h)) ∧
      ∀ K k : ℕ, ∃ h, k ≤ h ∧ k ≤ t h ∧
        W.hard h (depthCap h (t h) + K * (sampleBits h (t h) + logSize h)) := by
  obtain ⟨W,rich⟩ := frequent_records
  obtain ⟨t,poly,grow,cap,past⟩ := slow_clock (R := W.record) (decide_records W) rich
  exact ⟨W,t,poly,grow,cap,at_records rich past grow⟩

end Jet
