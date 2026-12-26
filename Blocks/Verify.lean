import Blocks.CheckLogic
import Blocks.CheckTime
import Blocks.Raw
import Blocks.Tables

namespace Delay

open Complexity

/-- Absorb the simulated clock and the polynomial verification overhead in
a single exponent independent of the padded length. -/
theorem absorb {w n q c : ℕ} (len : w = (c+1)*q+c) (d : ℕ) :
    w ≤ (n + q + 2) ^ ((c+2)*(d+1)) ∧
    (n + w + 2) ^ d ≤ (n + q + 2) ^ ((c+2)*(d+1)) := by
  have factor : c+1 ≤ (n + q + 2) ^ (c+1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have bound : n + w + 2 ≤ (n + q + 2) ^ (c+2) := by
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right (n + q + 2) factor)
    rw [len]
    nlinarith
  rw [pow_mul]
  constructor
  · exact (show w ≤ n+w+2 by omega).trans
      (bound.trans (Nat.le_self_pow (by omega) _))
  · exact (Nat.pow_le_pow_left bound d).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_succ d))

/-- A bounded verifier for every NEXP language with an arbitrary fixed reporter.
No semantic promise on the reporter is needed to compile this machine. -/
theorem build_verifier {H : Lang} (hH : H ∈ NEXP) (M : TuringMachine) :
    ∃ V a b, verifier H (guard M) V a b := by
  obtain ⟨a, A, c, h⟩ := hH
  have ha : recognizes A a c H := h
  obtain ⟨V, d, run⟩ := raw_check (check_pdec M A a c)
  refine ⟨V, a, (c+2)*(d+1), ?_, ?_⟩
  · intro z w t out
    exact check_sound ha M ((run z w).2 t out)
  · intro z x lt eq ok hx
    obtain ⟨w, len, yes⟩ := check_complete ha M lt eq ok hx
    obtain ⟨size, time⟩ := absorb (n := z.length) len d
    exact ⟨w, size, outputs_mono ((run z w).1 yes) time⟩

/-- The only machine still required here is an unbounded recognizer of the
finite circuit lower bound predicate for H. -/
theorem pad_nexp {H : Lang} (hH : H ∈ NEXP) (hard : H ∉ NC 1)
    {M : TuringMachine} (search : reports H M) :
    ∃ L ∈ NSUBEXP, L ∉ NC 1 := by
  obtain ⟨_, _, _, run⟩ := build_verifier hH M
  exact delayed_padding hard search run

end Delay
