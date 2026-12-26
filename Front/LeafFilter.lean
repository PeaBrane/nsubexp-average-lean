import Front.Butterfly

namespace Front
open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

private theorem runLayers_snoc (c : R) (l : List X) (i : X) (f : Finset X → R) :
    runLayers c (l ++ [i]) f = layer c i (runLayers c l f) := by
  simp [runLayers, List.foldl_append]

/-- The value at a set disjoint from `W` is unaffected by all updates indexed by `W`. -/
theorem layers_filter (c : R) (l : List X) (W : Finset X) (f : Finset X → R) (U : Finset X)
    (hd : Disjoint U W) :
    runLayers c l f U = runLayers c (l.filter fun i ↦ decide (i ∉ W)) f U := by
  induction l using List.reverseRecOn generalizing U with
  | nil => rfl
  | append_singleton l i ih =>
    rw [runLayers_snoc, List.filter_append]
    by_cases hi : i ∈ W
    · have hu : i ∉ U := fun h ↦ Finset.disjoint_left.mp hd h hi
      have hskip : [i].filter (fun j ↦ decide (j ∉ W)) = [] := by simp [List.filter_singleton, hi]
      rw [hskip, List.append_nil, layer, if_neg hu]
      exact ih U hd
    · have hkeep : [i].filter (fun j ↦ decide (j ∉ W)) = [i] := by simp [List.filter_singleton, hi]
      have he : Disjoint (U.erase i) W := hd.mono_left (erase_subset i U)
      rw [hkeep, runLayers_snoc, layer, layer, ih U hd, ih (U.erase i) he]

theorem layers_sum_map {J : Type} [Fintype J] (c : R) (l : List X)
    (f : J → Finset X → R) (U : Finset X) :
    runLayers c l (fun V ↦ ∑ j, f j V) U = ∑ j, runLayers c l (f j) U := by
  induction l using List.reverseRecOn generalizing U with
  | nil => rfl
  | append_singleton l i ih =>
    by_cases h : i ∈ U
    · simp only [runLayers_snoc, layer, if_pos h, ih U, ih (U.erase i), sum_add_distrib, mul_sum]
    · simp only [runLayers_snoc, layer, if_neg h, ih U]

end Front
