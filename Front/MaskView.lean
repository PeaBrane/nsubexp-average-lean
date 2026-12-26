import Front.MaskProgram

namespace Front
open Finset

theorem univ_projection {m : ℕ} (x y : Fin m → Bool) :
    projectionCost (fun _ : Unit ↦ (univ : Finset (Fin m))) () x y = hammingDist x y := by
  unfold projectionCost hammingDist
  refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Subtype.ext h
  · intro i hi
    exact ⟨⟨i, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩

private theorem copyIndex_parts {i j : ℕ} {b c : Bool} (h : copyIndex i b = copyIndex j c) :
    i = j ∧ b = c := by
  cases b <;> cases c <;> simp [copyIndex] at h ⊢ <;> omega

theorem maskList_mem {m : ℕ} (x : Fin m → Bool) (s : Fin m × Bool) :
    copyIndex s.1.val s.2 ∈ maskList (List.range m) (viewLabel Fin.val (List.finRange m) x) ↔
      s ∈ wordMask x := by
  have bit (i : Fin m) : decide (i.val ∈ viewLabel Fin.val (List.finRange m) x) = x i := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact mem_viewLabel Fin.val (List.finRange m) (fun _ _ h ↦ Fin.ext h) (by simp) x i
  rw [maskList, List.mem_map, wordMask, mem_image]
  constructor
  · rintro ⟨j, _, h⟩
    obtain ⟨hj, hb⟩ := copyIndex_parts h
    subst j
    exact ⟨s.1, mem_univ _, Prod.ext rfl ((bit s.1).symm.trans hb)⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, congrArg (copyIndex i.val) (bit i)⟩

end Front
