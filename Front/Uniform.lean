import Front.Source
import CslibFrontier.Computability.Circuit.Boolean.NCCollapse
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

/-! # A uniform depth bound for all functions within a polynomial size budget -/

namespace Front

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

private def WithinDepth {n : ℕ} (f : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ C : Circuit Boolean.signature n 1,
    C.Computes Boolean.interpretation (single f) ∧ C.depth ≤ d

private theorem some_depth {n : ℕ} (f : BooleanFunction n) : ∃ d, WithinDepth f d := by
  obtain ⟨C, hC, _⟩ :=
    exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := single f)
  exact ⟨C.depth, C, hC, le_rfl⟩

/-- One extra gate includes the false function even at width and budget zero.
Maximize the minimum ordinary circuit depth, counting negations and constants. -/
private theorem worst_slice (n m : ℕ) :
    ∃ g : BooleanFunction n, complexity Boolean.interpretation (single g) ≤ m + 1 ∧
      ∀ f : BooleanFunction n, complexity Boolean.interpretation (single f) ≤ m →
        ∀ d, WithinDepth g d → WithinDepth f d := by
  classical
  let fs := Finset.univ.filter fun f : BooleanFunction n ↦
    complexity Boolean.interpretation (single f) ≤ m + 1
  have ne : fs.Nonempty := by
    refine ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (Synthesis.const (s := inputs n) false).complexity_le.trans (Nat.succ_pos m)
  obtain ⟨g, hg, hmax⟩ := fs.exists_max_image (fun f ↦ Nat.find (some_depth f)) ne
  refine ⟨g, (Finset.mem_filter.mp hg).2, fun f hf d hd ↦ ?_⟩
  have hmem : f ∈ fs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.trans (Nat.le_succ m)⟩
  have hmin : Nat.find (some_depth f) ≤ d :=
    (hmax f hmem).trans (Nat.find_min' (some_depth g) hd)
  obtain ⟨C, hC, hdepth⟩ := Nat.find_spec (some_depth f)
  exact ⟨C, hC, hdepth.trans hmin⟩

/-- A single coefficient works at every width for every function within the size budget.
Only the language assembled from the worst slices needs the fixed-level collapse. -/
theorem uniform_depth (h : Collapse) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∃ d : ℕ, ∀ (n : ℕ) (f : BooleanFunction n),
      complexity Boolean.interpretation (single f) ≤ s n →
        ∃ C : Circuit Boolean.signature n 1,
          C.Computes Boolean.interpretation (single f) ∧ C.depth ≤ d * (Nat.log 2 n + 1) := by
  choose g hg hmax using fun n ↦ worst_slice n (s n)
  have hp : Language.ofSlices g ∈ PPoly := by
    refine mem_PPoly.mpr ((hs.add (PolynomiallyBounded.const 1)).mono_of_le fun n ↦ ?_)
    rw [Language.slice_ofSlices]
    exact hg n
  have hEval := h circuitEvalLanguage (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P))
  have hnc : Language.ofSlices g ∈ NC 1 := by
    rw [← (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hEval).1]
    exact hp
  obtain ⟨d, _, _, hD⟩ := PolylogDepth.mem_iff.mp hnc
  refine ⟨d, fun n f hf ↦ ?_⟩
  obtain ⟨C, hC, hdepth, _⟩ := hD n
  rw [Language.slice_ofSlices] at hC
  rw [pow_one] at hdepth
  exact hmax n f hf _ ⟨C, hC, hdepth⟩

end Front
