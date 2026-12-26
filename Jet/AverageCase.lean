import Jet.Runner
import Jet.Recognizes
import Jet.EvenChecker
import Jet.OddChecker
import Jet.StructuredProof
import Jet.TaggedHard

/-! Qualitative average-case formula and circuit lower bounds for one language
in the intersection defining NSUBEXP. -/
namespace Jet
open Filter Complexity

namespace Chain

theorem tagged_verifier {W : Tester} {r : List Bool → Cslib.Complexity.PrenexCNF}
    {c N K : ℕ} {t : ℕ → ℕ} (red : Reduces r c N) (time : PTime enc t)
    (valid : ∀ h ≥ K, K ≤ t h → Ready W r c K h (t h)) :
    UniformVerifier t (tagged W r c K t) := by
  obtain ⟨R⟩ := runner W c
  obtain ⟨E⟩ := even_checker R K red.2.1
  obtain ⟨O⟩ := odd_checker R K
  exact verified_input time (combined_time E O red.2.1)
    (combined_sound E O valid) (combined_complete E O valid)

/-- The threshold can be chosen large enough for both hardness and verification.
The schedule, language and infinite set are fixed before any exponent is chosen. -/
theorem verified_tagged_hard :
    ∃ W r c K t, UniformVerifier t (tagged W r c K t) ∧ Tendsto t atTop atTop ∧
      ∃ I : Set ℕ, AverageCaseHardOn (tagged W r c K t) I := by
  obtain ⟨W,rich⟩ := frequent_records
  obtain ⟨t,poly,grow,cap,past⟩ := slow_clock (R := W.record) (decide_records W) rich
  obtain ⟨r,c,N,red⟩ := reduces
  obtain ⟨M,room⟩ := room_for_large W c
  let K := M + N + spread W c + 1
  have hN : N ≤ K := by unfold K; omega
  have hk : spread W c ≤ K := by unfold K; omega
  have valid : ∀ h ≥ K, K ≤ t h → Ready W r c K h (t h) := by
    intro h hh ht
    have large : M ≤ h := by unfold K at hh; omega
    exact ready red hN hk (room h large (t h) (cap h)) hh ht (cap h)
  exact ⟨W,r,c,K,t,tagged_verifier red poly valid,grow,
    common_lengths rich past grow (Nat.succ_pos _) (selection red cap hN hk)⟩

end Chain

/-- One language in NSUBEXP has negligible uniform correlation with polynomial-size
binary formulas and logarithmic-depth circuits on a common infinite set of lengths. -/
theorem nsubexp_average_case :
    ∃ L ∈ Delay.NSUBEXP, ∃ I : Set ℕ, AverageCaseHardOn L I ∧ FormulaHardOn L I := by
  obtain ⟨W,r,c,K,t,v,grow,I,hard⟩ := Chain.verified_tagged_hard
  exact ⟨Chain.tagged W r c K t,v.member grow,I,hard,hard.formulas⟩

theorem nsubexp_average_case_not_nc_one :
    ∃ L ∈ Delay.NSUBEXP, L ∉ Complexity.NC 1 ∧
      ∃ I : Set ℕ, AverageCaseHardOn L I ∧ FormulaHardOn L I := by
  obtain ⟨L,sub,I,hard,formulas⟩ := nsubexp_average_case
  exact ⟨L,sub,hard.not_mem_nc_one,I,hard,formulas⟩

end Jet
