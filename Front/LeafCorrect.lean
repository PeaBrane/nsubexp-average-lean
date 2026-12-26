import Front.FiberSum
import Front.LeafWidth
import Front.VisibleGate
import Front.SubsetGroup

namespace Front
open Finset

variable {J X I R : Type} [Fintype X] [DecidableEq X] [DecidableEq J] [Fintype J]
  [CommRing R] (U : J → Finset X) {n m : ℕ} (e : LeafIndex U ≃ Fin n) (f : Finset X ≃ Fin m)
  (keys : List (LeafIndex U)) (d : LeafIndex U) (xs : List X) (t : ℕ)

private theorem collect_terms (nd : keys.Nodup) (cover : ∀ a, a ∈ keys)
    (len : keys.length ≤ 2 ^ t) (z : ℕ → R) (s : Finset X) :
    evalRow (indexCode e (visibleGate U) xs ++ (bySubset U keys).code e f d t) z (f s).val =
      ∑ j, leafTerm xs (U j) (leafExtend U (fun b => z (e b).val) j) s := by
  rw [evalRow_append, GroupOrder.code_eval _ _ _ _ _ (bySubset_valid _ _ nd)
    (bySubset_small _ _ len), bySubset_sum _ _ nd cover]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : s ∈ (univ \ U j).powerset
  · rw [dite_eq_left h]
    exact visibleGate_eval U e xs z ⟨j,⟨s,h⟩⟩
  · have overlap : ¬ Disjoint s (U j) := fun hd =>
      h (mem_powerset.mpr (subset_univ_sdiff_iff.mpr hd))
    rw [dite_eq_right h, leafTerm, if_neg overlap]

/-- No restriction on the values loaded at the leaf. -/
theorem leafRows_eval (nd : keys.Nodup) (cover : ∀ a, a ∈ keys)
    (len : keys.length ≤ 2 ^ t) (z : ℕ → R) (i : I) (x : Points I X) :
    evalRow (leafRows U e f keys d xs t) z (f (readSubset i x)).val =
      leafFinish i xs U (fun a => z (e a).val) x := by
  rw [leafRows, evalRow_append, subsetGate_eval]
  apply congrArg (fun g => runLayers (1 : R) xs.reverse g (readSubset i x))
  exact funext (collect_terms U e f keys d xs t nd cover len z)

end Front
