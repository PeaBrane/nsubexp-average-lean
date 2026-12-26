import Front.SlotStream

/-! The table of symbolic products is shared across all rows and fixings. -/
namespace Front
open Cslib.Circuits SumsOfProducts

namespace ReadProduct
variable {A B : Type} (f : A → B)

def map : ReadProduct A → ReadProduct B
  | .masked => .masked
  | .reads xs => .reads (xs.map f)

theorem map_mul (x y : ReadProduct A) : (x*y).map f = x.map f * y.map f := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · rename_i xs ys
    exact congrArg ReadProduct.reads (List.map_append (f := f) (l₁ := xs) (l₂ := ys))

theorem slots_map (x : ReadProduct A) : (x.map f).slots = x.slots.map f := by
  cases x <;> rfl

end ReadProduct

theorem Schedule.requests_map {d : ℕ} {I X J A B : Type} {U : J → Finset X}
    (tree : Schedule d I X J U) [Fintype X] [DecidableEq X] [Fintype J]
    (request : Factors I X J A) (f : A → B) (k : tree.network.Key) :
    tree.requests (fun j i x => f (request j i x)) k = (tree.requests request k).map f := by
  refine tree.load_rel (fun _ (a : ReadProduct A) (b : ReadProduct B) => b = a.map f)
    (fun _ => rfl) (fun h => h) ?_ 1 (fun j i z => ReadProduct.reads [request j i z])
    (fun j i z => ReadProduct.reads [f (request j i z)]) (fun _ _ _ => rfl) k
  intro n a b r s hr hs
  rw [hr, hs, ReadProduct.map_mul]

abbrev SlotPattern (p : ℕ) := ChunkTerm (blockCount p) × Fin (blockCount p) × CoreWords p

variable {p : ℕ} (tree : CoreSchedule p)

def patternTable : tree.network.Key → ReadProduct (SlotPattern p) :=
  tree.requests fun j i z => (j,i,z)

def fillSlot (h : Fits p) (C : Circuit Boolean.signature p 1) (r : RowIndex C) (u : Fixing p)
    (s : SlotPattern p) : FactorSlot := coreSlot h C r u s.1 s.2.1 s.2.2

theorem fill_pattern (h : Fits p) (C : Circuit Boolean.signature p 1)
    (r : RowIndex C) (u : Fixing p) (k : tree.network.Key) :
    coreReads tree h C r u k = (patternTable tree k).map (fillSlot h C r u) :=
  tree.requests_map (fun j i z => (j,i,z)) (fillSlot h C r u) k

theorem pattern_entries :
    tree.network.size * blockCount p ≤ 2 ^ coreBits p * blockCount p ^ 4 := by
  rw [tree.network_size]
  have b := tree.inputs_le
  rw [tree.entries_eq _ le_rfl, Nat.card_eq_fintype_card, core_card] at b
  refine (Nat.mul_le_mul_right _ b).trans ?_
  have poly : 5 ^ (Nat.log 2 p / 64) ≤ blockCount p ^ 3 := tree_cost _
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ poly)).trans_eq ?_
  ring

end Front
