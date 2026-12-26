import Front.RealProduct

namespace Front

open Cslib.Circuits SumsOfProducts

/-- A genuine slot carries a nonempty suffix, whereas the padding slot has none. -/
theorem entry_used {p : ℕ} {tree : CoreSchedule p} {C : Circuit Boolean.signature p 1}
    (h : Fits p) (r : RowIndex C) (u : Fixing p) (k : tree.network.Key) (i : Fin (blockCount p)) :
    0 < (Layout.entry h (tree := tree) (C := C) (r, u, k, i)).2.2.2.length ↔
      i.val < (coreReads tree h C r u k).slots.length := by
  let xs := (coreReads tree h C r u k).slots
  have used : ∀ s ∈ xs, 0 < s.2.2.2.length := by
    refine tree.requests_all (coreSlot h C r u) (fun s ↦ 0 < s.2.2.2.length) ?_ k
    intro j b z
    change 0 < (boolsOf j.1).length
    rw [length_boolsOf]
    exact pow_pos ((Nat.zero_lt_succ 1).trans_le h.large) _
  change 0 < (xs.getD i.val Layout.pad).2.2.2.length ↔ i.val < xs.length
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i.val < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact ⟨fun _ ↦ hi, fun _ ↦ used _ (List.getElem_mem (l := xs) hi)⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    simp [Layout.pad, hi]

theorem coreReads_nonempty {p : ℕ} (tree : CoreSchedule p) (h : Fits p)
    (C : Circuit Boolean.signature p 1) (r : RowIndex C) (u : Fixing p) (k : tree.network.Key) :
    coreReads tree h C r u k ≠ ReadProduct.reads [] := by
  rw [fill_pattern]
  cases he : patternTable tree k with
  | masked => intro eq; cases eq
  | reads xs =>
    cases xs with
    | nil => exact (pattern_nonempty tree k he).elim
    | cons => intro eq; cases eq

end Front
