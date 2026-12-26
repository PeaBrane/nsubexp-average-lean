import Front.WordScan
import Front.MaskView
import Front.SlotIndex

namespace Front
open Finset

theorem buildMasks_spec (a N : ℕ) (big : 2 ^ (64 * (a+1)) ≤ N) :
    ∃ (W : Fin (2^a) → Finset (Slots a)) (labels : Fin (2^a) → SubsetLabel),
      buildMasks a (List.range N) = List.ofFn labels ∧
      (∀ i s, (slotIndex a s).val ∈ labels i ↔ s ∈ W i) ∧
      (∀ i j, i ≠ j → 16*(a+1) ≤ (W j \ W i).card) := by
  let m := 64 * (a+1)
  let E := fun _ : Unit => (univ : Finset (Fin m))
  obtain ⟨v, eq, far⟩ := scanWords_spec (b := a) (n := 2^a) big E [()]
    (by simp) (by simp [E, m]; omega) (by simp)
  have all : viewSets Fin.val (List.finRange m) E [()] = [List.range m] := by
    simp [viewSets, E, labelSet, coordList]
  rw [all] at eq
  refine ⟨fun i => wordMask (v i),
    fun i => maskList (List.range m) (viewLabel Fin.val (List.finRange m) (v i)), ?_, ?_, ?_⟩
  · simp only [buildMasks, eq, List.map_ofFn, Function.comp_def, m]
  · intro i s
    rw [slotIndex_val]
    exact maskList_mem (v i) s
  · intro i j ne
    have h := far i j ne ()
    simp only [E, card_univ, Fintype.card_fin, univ_projection] at h
    rw [card_wordMask_sdiff]
    unfold m at h
    omega

end Front
