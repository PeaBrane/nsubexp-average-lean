import Blocks.Encode
import Blocks.Decode
import Blocks.DecideCode

namespace Delay

open Complexity

/-- Translate a total decidable predicate on pairs to raw one-bit acceptances. -/
theorem raw_report {P : ℕ × ℕ → Prop}
    (hp : CDec enc P) :
    ∃ M : TuringMachine, ∀ i j, P (i, j) ↔ ∃ t, seen M t i j := by
  classical
  have readPair : PTime (fun p : ℕ × ℕ ↦ enc (encode p)) (fun p ↦ p) :=
    PTime.of_encode PTree.self
  have check : CDec (fun p ↦ enc (encode p)) P := hp.pull id readPair
  have write : CTime (fun p ↦ enc (encode p)) (fun p ↦ [decide (P p)]) := by
    have single : PTime (fun p ↦ enc (decide (P p))) (fun p ↦ [decide (P p)]) :=
      .cons PTree.self .nil
    exact CTree.lift check single
  obtain ⟨t, ev⟩ := write
  obtain ⟨M, _, run, _⟩ := t.exists_machine
  refine ⟨M, fun i j ↦ ?_⟩
  obtain ⟨s, hs⟩ := ev (i, j)
  have out := run (encode (i, j)) [decide (P (i, j))] s hs
  constructor
  · intro h
    exact ⟨_, by simpa only [seen, h, decide_true] using out⟩
  · rintro ⟨_, h⟩
    simpa using out.unique h

theorem reporter {H : Lang} (member : H ∈ NEXP) : ∃ M, reports H M := by
  have codes := decide_code (decidable_nexp member)
  let pars (p : ℕ × ℕ) := (p.2, p.2 ^ (p.1*p.1), p.1*p.1 * p.2.log2 ^ 1)
  have parms : CTime enc pars := by unfold pars; computable
  have test : CDec enc (fun p : ℕ × ℕ ↦
      codeExists H p.2 (p.2 ^ (p.1*p.1)) (p.1*p.1 * p.2.log2 ^ 1)) :=
    codes.cdec.along pars parms
  have dec : CDec enc (fun p : ℕ × ℕ ↦ 2 ≤ p.2 ∧
      ¬codeExists H p.2 (p.2 ^ (p.1*p.1)) (p.1*p.1 * p.2.log2 ^ 1)) := by
    computable
  apply raw_report (P := fun p ↦ hard H p.1 p.2)
  refine dec.congr fun p ↦ and_congr_right fun _ ↦ not_congr ?_
  exact ⟨encode_circuit, decode_circuit⟩

end Delay
