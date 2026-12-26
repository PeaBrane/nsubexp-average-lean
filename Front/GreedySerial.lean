import Front.GreedyLabels

namespace Front

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
   (c : X → ℕ) (xs : List X) (E : I → Finset X) (is : List I)

def viewSets := is.map fun i => labelSet c xs (E i)

theorem clashes_eq (hc : Function.Injective c) (cover : ∀ x, x ∈ xs)
    (nd : xs.Nodup) (allI : ∀ i, i ∈ is) (x y : X → Bool) :
    clashes (viewSets c xs E is) (viewLabel c xs x) (viewLabel c xs y) = viewClash E x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [clashes, viewSets, List.any_map, List.any_eq_true, Function.comp_apply, nearOn,
    differing_count c xs hc cover nd, labelSet_length c xs nd cover,
    allI, true_and, viewClash, closeTo, projectionCost, decide_eq_true_eq]

theorem chooseViews_eq (hc : Function.Injective c) (cover : ∀ x, x ∈ xs)
    (nd : xs.Nodup) (allI : ∀ i, i ∈ is) (words : List (X → Bool)) :
    chooseViews (viewSets c xs E is) (words.map (viewLabel c xs)) =
      (words.eraseDupsBy (viewClash E)).map (viewLabel c xs) :=
  eraseDups_map _ _ _ (clashes_eq c xs E is hc cover nd allI) _

end Front
