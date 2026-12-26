import Blocks.Report
import Blocks.Verify
import Blocks.Restriction

/-! One language in the intersection of all root-time classes. -/

namespace Delay

open Complexity

theorem root_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Nat.findGreatest (fun z ↦ z ^ r ≤ n) n = Nat.nthRoot r n := by
  have ne : r ≠ 0 := by omega
  have small : Nat.nthRoot r n ^ r ≤ n := (Nat.le_nthRoot_iff ne).mp le_rfl
  apply Nat.le_antisymm
  · exact (Nat.le_nthRoot_iff ne).mpr
      (Nat.findGreatest_spec (P := fun z ↦ z ^ r ≤ n) (Nat.zero_le n)
        (show (0 : ℕ) ^ r ≤ n by rw [zero_pow ne]; exact Nat.zero_le _))
  · exact Nat.le_findGreatest ((Nat.le_self_pow ne _).trans small) small

theorem mem_nsubexp_iff {L : Lang} :
    L ∈ NSUBEXP ↔ ∀ r : ℕ, 1 ≤ r → L ∈ NTIME (fun n ↦ 2 ^ Nat.nthRoot r n) := by
  change (∀ r : ℕ, 1 ≤ r → L ∈ NTIME
    (fun n ↦ 2 ^ Nat.findGreatest (fun z ↦ z ^ r ≤ n) n)) ↔ _
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  simp_rw [root_eq hr]

theorem nsubexp_of_nexp (h : ∃ H ∈ NEXP, H ∉ NC 1) :
    ∃ L ∈ NSUBEXP, L ∉ NC 1 := by
  obtain ⟨H, member, hard⟩ := h
  obtain ⟨M, search⟩ := reporter member
  exact pad_nexp member hard search

theorem nsubexp_subset_nexp : NSUBEXP ⊆ NEXP := by
  intro L hL
  have h := hL 1 le_rfl
  have root (n : ℕ) : Nat.findGreatest (fun z ↦ z ^ 1 ≤ n) n = n :=
    Nat.le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl (by simp))
  refine ⟨1, ?_⟩
  simp_rw [root] at h
  simpa only [pow_one] using h

/-- This equivalence does not assume a computable rate of growth for hard lengths. -/
theorem separation_iff :
    (∃ L ∈ NSUBEXP, L ∉ NC 1) ↔ (∃ H ∈ NEXP, H ∉ NC 1) :=
  ⟨fun ⟨L, hL, hard⟩ ↦ ⟨L, nsubexp_subset_nexp hL, hard⟩, nsubexp_of_nexp⟩

end Delay

namespace SumsOfProducts

open Filter Complexity

/-- Two explicit mathematical hypotheses remain. -/
theorem transfer_from_tables {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (W : ∀ h, Set (BoolFun (Fin (p h))))
    (resists : ¬ (∀ᶠ h in atTop, (W h).Nonempty → ∃ w ∈ W h, passesTest w))
    (easy : NEXP ⊆ NC 1 → ∃ d : ℝ, ∀ᶠ h in atTop, (W h).Nonempty →
      ∃ w ∈ W h, HasDepth w (d * Real.logb 2 (p h))) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ NC 1 :=
  Delay.nsubexp_of_nexp (nexp_from_tables hp W resists easy)

end SumsOfProducts
