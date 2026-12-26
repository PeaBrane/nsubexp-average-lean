import Front.FiberCode

namespace Front
open Finset

variable {J X : Type} [Fintype X] [DecidableEq X] (U : J → Finset X)

def visibleDrop (i : X) (a : LeafIndex U) : LeafIndex U :=
  ⟨a.1, a.2.val.erase i, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp a.2.property))⟩

def visibleGate (i : X) (a : LeafIndex U) : IndexedGate (LeafIndex U) :=
  if i ∈ a.2.val then ((true,false), a, visibleDrop U i a)
  else ((false,false), a, a)

def subsetGate (i : X) (s : Finset X) : IndexedGate (Finset X) :=
  if i ∈ s then ((false,true), s, s.erase i) else ((false,false), s, s)

def bySubset [DecidableEq J] (keys : List (LeafIndex U)) : GroupOrder (LeafIndex U) (Finset X) :=
  let members (s : Finset X) := keys.filter fun a => decide (a.2.val = s)
  ⟨fun a => a.2.val, members, fun a => (members a.2.val).idxOf a⟩

def leafRows [DecidableEq J] {n m : ℕ} (e : LeafIndex U ≃ Fin n) (f : Finset X ≃ Fin m)
    (keys : List (LeafIndex U)) (d : LeafIndex U) (xs : List X) (t : ℕ) : RowCode :=
  (indexCode e (visibleGate U) xs ++ (bySubset U keys).code e f d t) ++
    indexCode f subsetGate xs.reverse

end Front
