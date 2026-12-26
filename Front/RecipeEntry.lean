import Front.BitPlacement

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1)
    (r : RowIndex C) (u : Fixing p)

def makeRecipe (s : SlotPattern p) : Recipe :=
  (((rowSerial C r).val, s.2.1.val), (numberKey s.1.2.1, numberKey s.1.2.2),
    sources h s.2.2, boolsOf s.1.1)

theorem run_makeRecipe (s : SlotPattern p) :
    runRecipe ((freeNumber p u).val, makeRecipe h C r s) = fillSlot h C r u s := by
  simp only [runRecipe, makeRecipe, sources_eq]
  rfl

variable (tree : CoreSchedule p)

abbrev PatternPos (tree : CoreSchedule p) (C : Circuit Boolean.signature p 1) :=
  RowIndex C × tree.network.Key × Fin (blockCount p)

def recipeEntry (q : PatternPos tree C) : Recipe :=
  (((patternTable tree q.2.1).slots[q.2.2.val]?).map (makeRecipe h C q.1)).getD padRecipe

theorem run_recipeEntry (q : PatternPos tree C) :
    runRecipe ((freeNumber p u).val, recipeEntry h C tree q) =
      Layout.entry h (tree := tree) (C := C) (q.1,u,q.2) := by
  unfold Layout.entry
  rw [fill_pattern, ReadProduct.slots_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  unfold recipeEntry
  cases (patternTable tree q.2.1).slots[q.2.2.val]? with
  | none => rfl
  | some s => exact run_makeRecipe h C q.1 u s

theorem recipeEntry_bits (q : PatternPos tree C) :
    let l := (recipeEntry h C tree q).2.2.1
    l.length ≤ p ∧ ∀ s ∈ l, s.2.2 ≤ p := by
  unfold recipeEntry
  cases (patternTable tree q.2.1).slots[q.2.2.val]? with
  | none => simp [padRecipe]
  | some s =>
    change (sources h s.2.2).length ≤ p ∧ ∀ t ∈ sources h s.2.2, t.2.2 ≤ p
    refine ⟨?_, ?_⟩
    · rw [sources, List.length_ofFn]
      exact Nat.sub_le _ _
    · intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact sourceAt_bound h s.2.2 i

end Front
