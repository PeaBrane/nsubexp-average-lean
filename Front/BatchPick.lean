import Front.BatchPair

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Lookup preserves the batch bounds, including defaults for out-of-range indices. -/
theorem Batch.pick {α : Type} {a : α ↪ List Bool}
    {table : TableInput → List α} {queries : TableInput → List ℕ}
    (ht : Batch a table) (hq : Batch encNat queries) (d : α) :
    Batch a (fun v ↦ (queries v).map fun i ↦ (table v).getD i d) := by
  have hd : FromTable a (fun _ ↦ d) :=
    (meta_fast.poly meta_narrow (ComputableInPolyTime.const d)).1
  have width := Narrow.const tableWidth (a d).length
  have tlen := table_list_bound ht.1
  have qlen := table_list_bound hq.1
  refine ⟨hd.gather ht.1 hq.1 tlen qlen width ht.2 hq.2 ?_, (ht.2.add width).mono ?_⟩
  · refine (tlen.add qlen).table_size.mono fun v ↦ ?_
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_of_lt (Nat.lt_size_self _)))
  · intro v
    apply listMax_le
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [List.getD_eq_getElem?_getD]
    cases h : (table v)[i]? with
    | none => exact Nat.le_add_left _ _
    | some y =>
      have le := le_listMax (f := fun z ↦ (a z).length) (List.mem_of_getElem? h)
      exact le.trans (Nat.le_add_right _ _)

end Front
