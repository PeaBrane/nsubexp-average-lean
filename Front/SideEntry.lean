import Front.SuffixEntry
import Front.ChildIndex
import Front.RouteSpec

namespace Front
open Finset

variable {l a : ℕ}

def suffixLabel (U : Finset (Prefix a ⊕ Fin l)) :=
  labelSet Fin.val (List.finRange l) U.toRight

def orientLabel (v : Fin l → Bool) := viewLabel Fin.val (List.finRange l) v

theorem ordered_univ {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (c : X ≃ Fin n) :
    orderedLabel c univ = List.range n := by
  simp [orderedLabel, labelSet, serial_coords]

theorem sideEntry_spec (b : Bool) (U : Finset (Prefix a ⊕ Fin l)) (v : Fin l → Bool)
    (T : Finset (Suffix l)) :
    sideEntry b (orderedLabel (childIndex l) T) (suffixLabel U) (orientLabel v) =
      orderedLabel (childIndex l) (T ∩ sideSet U v b) := by
  unfold sideEntry orderedLabel labelSet
  rw [List.filter_map, List.filter_filter]
  apply congrArg (List.map _)
  apply congrArg (fun p => (serial (childIndex l) id).filter p)
  funext x
  have mem := mem_labelSet Fin.val (List.finRange l) Fin.val_injective (by simp) x.1 U.toRight
  have bit := mem_viewLabel Fin.val (List.finRange l) Fin.val_injective (by simp) v x.1
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, childIndex_shift, childIndex_test, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, mem_inter, sideSet_mem, suffixLabel, orientLabel, mem, mem_toRight]
  have he : decide (x.1.val ∈ viewLabel Fin.val (List.finRange l) v) = v x.1 :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact bit)
  rw [he]
  tauto

theorem sideEntry_full (b : Bool) (U : Finset (Prefix a ⊕ Fin l)) (v : Fin l → Bool) :
    sideEntry b (List.range (l*2)) (suffixLabel U) (orientLabel v) =
      orderedLabel (childIndex l) (sideSet U v b) := by
  rw [← ordered_univ (childIndex l), sideEntry_spec, univ_inter]

theorem jointEntry_spec (U : Finset (Prefix a ⊕ Fin l)) (v w : Fin l → Bool) (i j : ℕ) :
    jointEntry (List.range (l*2)) (suffixLabel U) (i,orientLabel v) (j,orientLabel w) =
      orderedLabel (childIndex l) (if i = j then univ else jointSet U v w) := by
  by_cases eq : i = j
  · simp only [jointEntry, ite_eq_left eq, ordered_univ]
  · simp only [jointEntry, ite_eq_right eq, sideEntry_full, sideEntry_spec, jointSet]

end Front
