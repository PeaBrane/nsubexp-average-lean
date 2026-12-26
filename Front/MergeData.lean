import Front.NodeProgram
import Front.JoinProgram
import Front.DecodedTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev MergeMeta := (ℕ × NodeInput) × RouteTables

def encMergeMeta := encProd (encProd encUnary encNodeInput) encRouteTables

def metaIDs (h : MergeMeta) := h.2.1.1.2

/-- Count from supplied IDs so even an invalid depth has a bounded unary result. -/
def metaPlayers (h : MergeMeta) :=
  ((metaIDs h).filter fun j => decide (j < 2 ^ (h.1.1 + 1))).length

def metaDims (h : MergeMeta) : RowDimensions :=
  ((metaPlayers h, h.1.2.1.2), prefixWidth h.1.2.1.1)

def metaGroups (h : MergeMeta) := groupIDs (metaPlayers h) (metaDims h).2 (metaIDs h)

def metaMasks (h : MergeMeta) := subsetTable h.2.1.1.1 (metaIDs h)

def childLeaf (z : LeafData) : ChildCode :=
  (((tabulateLeaf z).1.1.length, (tabulateLeaf z).1.2), buildLeaf z)

def childMerge (z : MergeMeta × Siblings) : ChildCode :=
  let h := z.1
  let w := z.2
  let g := (metaGroups h).length
  let m := (metaMasks h).length
  let t := h.2.1.2.length
  let count := g * ((m * w.1.1.1 + m * w.2.1.1.1) + t * w.2.2.1.1)
  let labels := decodedRows (metaPlayers h) (metaDims h).1.2 (metaDims h).2 (metaIDs h)
    w.1.1.2 h.2.2.2
  ((count, labels), joinRows ((g,h.2.1),w))

end Front
