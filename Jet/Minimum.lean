import Jet.Machine
import Jet.Adversary
import Jet.Formula
import Jet.Pack

/-! Minimum depth of all accepting tables at common lengths.
Store the decoder's wire values in the table beside the assignment. This keeps
the table independent of the depth multiplier. For each fixed multiplier a
shallow table would give a small circuit and shallow functions for every wire
of its bad-clause checker. A single short reader for that size cap suffices. -/

namespace Jet

open Filter Front Cslib Cslib.Circuits Cslib.Circuits.Boolean

def tables (S : Source) (x : List Bool) :
    Set ((Fin (width S x.length) → Bool) → Bool) :=
  pack S x '' {w | S.accepts x w}

private theorem obtain_data (S : Source) (a : ℕ) :
    ∃ (s : Polynomial ℕ) (N : ℕ), ∀ x : List Bool, N ≤ x.length →
    ∀ t ∈ tables S x, Easy t (a * (Nat.log 2 x.length + 1)) → S.hasData s x := by
  obtain ⟨s, hs⟩ := witness_budget (a + 1)
  obtain ⟨N, ht⟩ := eventually_atTop.mp (trace_data (2*a + 19))
  refine ⟨s, N, ?_⟩
  rintro x hx _ ⟨w, hw, rfl⟩ easy
  obtain ⟨hwit, hdec⟩ := unpack_easy S x w easy
  obtain ⟨W, sz, hW, val⟩ := trace_witness hwit
  refine ⟨W, sz.trans ((Nat.pow_le_pow_right two_pos ?_).trans (hs x.length)), ?_⟩
  · rw [Nat.add_mul, one_mul]
    omega
  have level := trace_checker S x W hdec hW
  apply ht _ (hx.trans (S.length_le x)) (S.checker x W)
  · intro wire
    obtain ⟨C, depth, hC⟩ := level wire
    refine ⟨C, depth.trans ?_, hC⟩
    have l := Nat.log_mono_right (b := 2) (S.length_le x)
    have mul := Nat.mul_le_mul_left a (Nat.add_le_add_right l 1)
    rw [Nat.add_mul, Nat.mul_assoc 2 a]
    omega
  · apply (S.checker_correct x W).mpr
    rw [show (fun y => W.eval interpretation y 0) = w from funext val]
    exact hw

private theorem late (S : Source) (u : ℕ → List Bool) (sel : Selected S u)
    (a m : ℕ) :
    ∃ h ≥ m, (tables S (u h)).Nonempty ∧
      ∀ t ∈ tables S (u h), ¬Easy t (a * (Nat.log 2 h + 1)) := by
  obtain ⟨s, N, data⟩ := obtain_data S a
  obtain ⟨V, M, read⟩ := S.readers s
  obtain ⟨h, hh, diff⟩ := sel.2.2 V (max m (max N M))
  obtain ⟨hm, hNM⟩ := max_le_iff.mp hh
  obtain ⟨hN, hM⟩ := max_le_iff.mp hNM
  have eq := (read (u h) (by rw [sel.1 h]; exact hM))
  have sound : u h ∈ V.language → u h ∈ S.H := (S.data_sound s _).comp eq.mp
  have yes : u h ∈ S.H := by
    by_contra no
    exact diff ⟨fun hx => (no hx).elim, sound⟩
  obtain ⟨w, hw⟩ := (S.correct _).mp yes
  refine ⟨h, hm, ⟨pack S (u h) w, w, hw, rfl⟩, fun t ht easy => ?_⟩
  apply diff
  refine ⟨fun _ => eq.mpr (data _ ?_ t ht ?_), sound⟩
  · rw [sel.1 h]
    exact hN
  · exact (congrArg (Easy t) (congrArg (fun n => a * (Nat.log 2 n + 1)) (sel.1 h))).mpr easy

/-- One family of accepting tables, one infinite set of nonempty lengths,
and every fixed depth multiplier on a tail of that same set. -/
theorem minimum_depth :
    ∃ (S : Source) (u : ℕ → List Bool), Selected S u ∧
    ∃ I : Set ℕ, I.Infinite ∧ (∀ h ∈ I, (tables S (u h)).Nonempty) ∧
      ∀ a : ℕ, ∀ᶠ h in atTop, h ∈ I →
        ∀ t ∈ tables S (u h), ¬Easy t (a * (Nat.log 2 h + 1)) := by
  obtain ⟨S, u, sel⟩ := selected_source
  choose f big nonempty hard using fun a => late S u sel a a
  refine ⟨S, u, sel, Set.range f, ?_, ?_, ?_⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    exact Nat.not_succ_le_self b ((big (b+1)).trans (hb (Set.mem_range_self (b+1))))
  · rintro _ ⟨a, rfl⟩
    exact nonempty a
  · intro a
    obtain ⟨B, hB⟩ := ((Set.finite_Iio a).image f).bddAbove
    filter_upwards [eventually_gt_atTop B] with h hh
    rintro ⟨i, rfl⟩ t ht ⟨C, low, eval⟩
    have hai : a ≤ i := le_of_not_gt fun hi => hh.not_ge (hB ⟨i, hi, rfl⟩)
    exact hard i t ht ⟨C, low.trans (Nat.mul_le_mul_right _ hai), eval⟩

end Jet
