import Front.LeafGates

namespace Front

open Finset

theorem idxOf_position {A : Type} [DecidableEq A] (l : List A) (nd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ i =>
      have ht : i < l.length := Nat.lt_of_succ_lt_succ hi
      have ne : l[i] ≠ a := fun h ↦ fresh (h ▸ List.getElem_mem ht)
      change (a :: l).idxOf l[i] = i + 1
      simp [List.idxOf_cons, ne, ne.symm, ih rest i ht]

variable {J X : Type} [DecidableEq J] [Fintype X] [DecidableEq X]
  (U : J → Finset X) (keys : List (LeafIndex U))

theorem bySubset_valid (nd : keys.Nodup) : (bySubset U keys).Valid := by
  intro s i hi
  let l := keys.filter fun a ↦ decide (a.2.val = s)
  change i < l.length at hi
  have mem : l[i] ∈ l := List.getElem_mem hi
  have eq : l[i].2.val = s := of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨eq, ?_⟩
  change ((bySubset U keys).group l[i].2.val).idxOf l[i] = i
  rw [eq]
  exact idxOf_position l (List.Nodup.filter _ nd) i hi

theorem bySubset_small {t : ℕ} (len : keys.length ≤ 2 ^ t) : (bySubset U keys).small t := by
  intro s
  exact (List.length_filter_le (fun a : LeafIndex U ↦ decide (a.2.val = s)) keys).trans len

/-- Each summand contributes its unique key for this subset if that key is admissible. -/
theorem bySubset_sum [Fintype J] {R : Type} [CommRing R] (nd : keys.Nodup)
    (cover : ∀ a, a ∈ keys) (v : LeafIndex U → R) (s : Finset X) :
    (((bySubset U keys).group s).map v).sum =
      ∑ j, if h : s ∈ (univ \ U j).powerset then v ⟨j, ⟨s, h⟩⟩ else 0 := by
  have uniq : ((bySubset U keys).group s).Nodup := List.Nodup.filter _ nd
  have members : ((bySubset U keys).group s).toFinset =
      univ.filter (fun a : LeafIndex U ↦ a.2.val = s) := by
    ext a
    simp [bySubset, cover a]
  rw [← List.sum_toFinset v uniq, members, Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : s ∈ (univ \ U j).powerset
  · rw [dif_pos h, Finset.sum_eq_single (⟨s, h⟩ : ↥((univ \ U j).powerset))]
    · simp
    · intro a _ ne
      exact if_neg (fun eq ↦ ne (Subtype.ext eq))
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    exact if_neg (fun eq : a.val = s ↦ h (eq ▸ a.property))

end Front
