import Front.MaskProgram

namespace Front
open Finset

theorem coordList (l : ℕ) : (List.finRange l).map Fin.val = List.range l := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem allWords {l N : ℕ} (big : 2^l ≤ N) :
    ∃ words : List (Fin l → Bool), (∀ x, x ∈ words) ∧
      subsetTable (List.range l) (List.range N) =
        words.map (viewLabel Fin.val (List.finRange l)) := by
  let repr := fun (s : Finset (Fin l)) (i : Fin l) => decide (i ∈ s)
  obtain ⟨f,eq⟩ := subsetTable_serial (Equiv.refl (Fin l)) (List.finRange l)
    (by simp) N big
  let words := (serial f id).map repr
  refine ⟨words,?_,?_⟩
  · intro x
    refine List.mem_map.mpr ⟨univ.filter fun i => x i,serial_onto f _,?_⟩
    funext i
    simp [repr]
  · have same (s : Finset (Fin l)) : (univ.filter fun i => repr s i) = s := by
      ext i
      simp [repr]
    simp only [Equiv.refl_apply] at eq
    rw [← coordList, eq, serial_keys f (labelSet _ _)]
    simp only [words, List.map_map, Function.comp_def, viewLabel, same]

variable {l N b n : ℕ} {I : Type} [Fintype I] [Nonempty I]

theorem scanWords_spec (big : 2 ^ l ≤ N) (E : I → Finset (Fin l)) (is : List I)
    (allI : ∀ i, i ∈ is) (large : ∀ i, 8 * b ≤ (E i).card) (small : n * Fintype.card I ≤ 2^b) :
    ∃ v : Fin n → Fin l → Bool,
      (scanWords (List.range l) (List.range N) (viewSets Fin.val (List.finRange l) E is)).take n =
        List.ofFn (fun i => viewLabel Fin.val (List.finRange l) (v i)) ∧
      ∀ j k, j ≠ k → ∀ i, (E i).card / 4 < projectionCost E i (v j) (v k) := by
  obtain ⟨words,cover,eq⟩ := allWords big
  obtain ⟨size,sep⟩ := greedy_views E words cover large small
  let ys := words.eraseDupsBy (viewClash E)
  let idx := fun i : Fin n => (⟨i.val,i.isLt.trans_le size⟩ : Fin ys.length)
  refine ⟨fun i => ys.get (idx i),?_,fun j k h => sep (idx j) (idx k)
    (fun e => h (Fin.ext (congrArg (fun z : Fin ys.length => z.val) e)))⟩
  rw [scanWords, eq, chooseViews_eq Fin.val (List.finRange l) E is Fin.val_injective
    (by simp) (List.nodup_finRange l) allI]
  apply List.ext_getElem
  · rw [List.length_take, List.length_map, List.length_ofFn, min_eq_left size]
  · intro i hi hj
    rw [List.getElem_take, List.getElem_map, List.getElem_ofFn]
    rfl

end Front
