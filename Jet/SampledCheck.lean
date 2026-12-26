import Jet.Even
import Jet.EntryCheck
import Jet.Records
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Point

/-! Derandomize the finite chain test with one accepted hard table.
The test circuit is fixed across seeds but may depend on the table. -/

namespace Jet
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.DepthPreservingBFNW.Internal
open Cslib.MCSP Finset

set_option maxRecDepth 4096 in
theorem many_satisfying {k m : ℕ} (f : BooleanFunction k)
    (C : Circuit signature m 1)
    (hard : ¬ Easy f (C.depth + reconCost k m))
    (all : ∀ z, C.eval interpretation (sample k m f z) 0 = true) :
    2 ^ m < 8 * C.satCount interpretation := by
  classical
  by_cases hm : 1 ≤ m
  · by_contra! rare
    have recovered : ∃ D : Circuit signature k 1,
        D.Computes interpretation (single f) ∧ D.depth ≤ C.depth + reconCost k m := by
      apply sample_recover hm f C
      simp only [all, Finset.filter_true, Finset.card_univ, BitString, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        div_self (by positivity : (2 : ℝ) ^ bfnwSeed k m ≠ 0)]
      have small : (C.satCount interpretation : ℝ) / 2 ^ m ≤ 1/8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [one_mul,mul_comm]
        exact_mod_cast rare
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    obtain ⟨D,ok,low⟩ := recovered
    exact hard ⟨D, low, fun x => congrFun (ok x) 0⟩
  · have pos : 0 < C.satCount interpretation :=
      Finset.card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,all (fun _ => false)⟩⟩
    have pow : 2 ^ m = (1:ℕ) := by rw [show m = 0 by omega,pow_zero]
    omega

/-- If the sampler misses every rejection, a shallow test must pass on more
than one eighth of uniform challenges. The implication form also permits
a conjunction of several checks in the same circuit. -/
theorem Tester.sample_count {K X : Type} [Fintype K] {W : Tester} {T : List Bool}
    {h D m w : ℕ} (hard : W.hard h D) (ok : W.accepts h T)
    (V : SuffixTest K X) (x : X) (bits : K ≃ BitString w)
    (C : Circuit signature (m * w) 1)
    (room : C.depth + reconCost (W.bits h) (m * w) ≤ D)
    (test : ∀ y, C.eval interpretation y 0 = true →
      V.accepts m x ((BitString.pointEquiv bits).symm y))
    (pass : ∀ z, C.eval interpretation
      (sample (W.bits h) (m * w) (tableFunction (W.bits h) T) z) 0 = true) :
    Fintype.card K ^ m < 8 * V.count m x := by
  classical
  have high := many_satisfying _ C ((Tester.lower hard room).2 T ok) pass
  let e : (Fin m → K) ≃ BitString (m * w) := BitString.pointEquiv bits
  have eq : Fintype.card K ^ m = 2 ^ (m * w) := by
    simpa [BitString,Fintype.card_fun] using Fintype.card_congr e
  have le : C.satCount interpretation ≤ V.count m x := by
    unfold Circuit.satCount SuffixTest.count
    apply Finset.card_le_card_of_injOn e.symm
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,test y (mem_filter.mp hy).2⟩
    · exact e.symm.injective.injOn
  rw [eq]
  exact high.trans_le (Nat.mul_le_mul_left 8 le)

namespace Chain
open Cslib.Complexity Polynomial

theorem sampled_entry {K : Type} [Field K] [Fintype K] {W : Tester}
    {h D w s : ℕ} {T : List Bool} {q : PrenexCNF} {bit : Bool}
    (hard : W.hard h D) (ok : W.accepts h T) (bits : K ≃ BitString w)
    (hc : EntryCheck q K s bit) (claim : ℕ → Fn (Coord q) K)
    (R : ℕ → Point (Coord q) K → K[X])
    (deg : ∀ j < (stages q).length, ∀ x, (R j x).natDegree ≤ s)
    (C : Circuit signature ((stages q).length * w) 1)
    (room : C.depth + reconCost (W.bits h) ((stages q).length * w) ≤ D)
    (circuit : ∀ y, C.eval interpretation y 0 = true →
      (test (last q) (stages q) claim R).accepts (stages q).length (embed (fun _ => false))
        ((BitString.pointEquiv bits).symm y))
    (pass : ∀ z, C.eval interpretation
      (sample (W.bits h) ((stages q).length * w) (tableFunction (W.bits h) T) z) 0 = true) :
    reports q claim bit := by
  by_contra wrong
  exact (hc.2 claim R wrong deg).not_gt
    (Tester.sample_count hard ok _ _ bits C room circuit pass)

end Chain
end Jet
