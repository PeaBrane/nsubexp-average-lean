import Blocks.Verify
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Foundations.Data.Nat.AffineBound

/-! Transfer Frontier's nondeterministic time class on bit strings to Shared verifiers. -/

namespace Front

open Complexity Cslib.Encoding Filter

private theorem pair_ptime :
    PTime enc (fun p : List Bool × List Bool ↦ encProd encBits encBits p) := by
  change PTime enc (fun p : List Bool × List Bool ↦
    (p.1.flatMap (fun b ↦ [true, b]) ++ [false]) ++ p.2)
  ptime

private theorem verifier_pdec (V : List Bool × List Bool → Bool) (k : ℕ) (M : TuringMachine)
    (run : ∀ p, M.Outputs (encProd encBits encBits p) [V p]
      (k * ((encProd encBits encBits p).length + 1))) :
    PDec enc (fun p ↦ V p = true) := by
  have clock : PTime enc (fun p ↦ k * ((encProd encBits encBits p).length + 1)) :=
    (PTime.const k).mulNat pair_ptime.length.succ
  refine (M.pdec_outputs pair_ptime (.const [true]) clock).congr fun p ↦ ?_
  constructor
  · intro h
    simpa only [h] using run p
  · intro h
    exact (List.cons.inj ((run p).unique h)).1

/-- Reject short certificates by comparing a power with a quotient of the given length. -/
private theorem length_pdec (a c : ℕ) :
    PDec enc (fun p : List Bool × List Bool ↦ (c + 1) * 2 ^ p.1.length ^ a + c ≤ p.2.length) := by
  have hx : PTime enc (fun p : List Bool × List Bool ↦ p.1.length ^ a) :=
    PTime.powConst (by ptime) a
  have hw : PTime enc (fun p : List Bool × List Bool ↦ (p.2.length - c) / (c + 1)) := by ptime
  refine (Delay.pow_le_pdec (.const 2) hx hw).congr fun p ↦ ?_
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos c), Nat.mul_comm _ (c + 1)]
  have : 0 < (c + 1) * 2 ^ p.1.length ^ a := by positivity
  omega

private theorem verifier_clock (a b : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, (n + 2 ^ n ^ a + 2) ^ b ≤ K * 2 ^ n ^ (a + 2) + K := by
  apply Nat.exists_le_mul_add_of_eventually_le
  filter_upwards [eventually_ge_atTop (2 * b + 2)] with n hn
  have hn' : 2 ≤ n ^ (a + 1) :=
    (show 2 ≤ n by omega).trans (Nat.le_self_pow (by omega) n)
  have h₁ : n < 2 ^ n ^ (a + 1) :=
    lt_of_le_of_lt (Nat.le_self_pow (by omega) n) Nat.lt_two_pow_self
  have h₂ : 2 ^ n ^ a ≤ 2 ^ n ^ (a + 1) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (by omega))
  have base : n + 2 ^ n ^ a + 2 ≤ 2 ^ (n ^ (a + 1) + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
    omega
  refine (Nat.pow_le_pow_left base b).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc
    _ ≤ (n ^ (a + 1) + n ^ (a + 1)) * b := Nat.mul_le_mul_right b (by omega)
    _ = n ^ (a + 1) * (2 * b) := by ring
    _ ≤ n ^ (a + 1) * n := Nat.mul_le_mul_left _ (by omega)
    _ = n ^ (a + 2) := (pow_succ n (a + 1)).symm

/-- The simulation is needed only for deterministic verifiers on pairs of words. -/
theorem frontier_nexp_subset
    (sim : ∀ {V : List Bool × List Bool → Bool} {t s : List Bool × List Bool → ℕ},
      Turing.MultiTapeTM.ComputableInTimeAndSpace V (encProd encBits encBits) encBool t s →
      ∃ M : TuringMachine, ∀ p, M.Outputs (encProd encBits encBits p) [V p] (t p)) :
    Cslib.Complexity.NEXP encBits ⊆ Complexity.NEXP := by
  intro L hL
  obtain ⟨a, ha⟩ := Cslib.Complexity.mem_NEXP_iff.mp hL
  obtain ⟨V, c, hV, spec⟩ := Cslib.Complexity.exists_verifier_of_mem_NTIME ha
  obtain ⟨k, hk, -⟩ := hV
  obtain ⟨M, run⟩ := sim hk
  obtain ⟨A, d, check⟩ :=
    Delay.raw_check ((length_pdec a c).and (verifier_pdec V k M run))
  obtain ⟨K, clock⟩ := verifier_clock a ((c + 2) * (d + 1))
  refine ⟨a + 2, A, K, fun x ↦ ?_⟩
  have correct (m : ℕ) (hm : (c + 1) * 2 ^ x.length ^ a + c ≤ m) :
      x ∈ L ↔ ∃ w : List Bool, w.length = m ∧ V (x, w) = true :=
    spec x m ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ c)) c).trans hm)
  constructor
  · intro hx
    obtain ⟨w, len, yes⟩ := (correct _ le_rfl).mp hx
    obtain ⟨size, time⟩ := Delay.absorb (n := x.length) len d
    exact ⟨w, size.trans (clock _),
      ((check x w).1 ⟨len.ge, yes⟩).mono (time.trans (clock _))⟩
  · rintro ⟨w, -, out⟩
    obtain ⟨size, yes⟩ := (check x w).2 _ out
    exact (correct w.length size).mpr ⟨w, rfl, yes⟩

end Front
