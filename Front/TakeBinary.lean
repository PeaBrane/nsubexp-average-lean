import Front.MaskProgram

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem countBelow (n k : ℕ) :
    ((List.range n).filter (fun i => decide (i < k))).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases lt : n < k <;> simp [lt] <;> omega

/-- Only the available part of the list is counted in unary. -/
theorem takeLabels_time {X : Type} {e : X ↪ List Bool} {ys : X → LabelList} {k : X → ℕ}
    (hy : ComputableInPolyTime ys e encLabels) (hk : ComputableInPolyTime k e encNat) :
    ComputableInPolyTime (fun z => (ys z).take (k z)) e encLabels := by
  unfold encLabels at hy ⊢
  have lt := binary_lt' (unary_to_binary.comp (snd encNat encUnary)) (fst encNat encUnary)
  have kept := filterWith lt hk (ComputableInPolyTime.range.comp (length_list' hy))
  have take := listTakeWithInput hy (length_list' kept)
  have same (z : X) :
      (ys z).take (((List.range (ys z).length).filter fun i => decide (i < k z)).length) =
        (ys z).take (k z) := by
    rw [countBelow]
    rcases le_total (ys z).length (k z) with h|h
    · rw [min_eq_left h, List.take_length, List.take_of_length_le h]
    · rw [min_eq_right h]
  simpa only [Function.comp_def, same] using take

end Front
