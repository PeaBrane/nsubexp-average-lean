import Front.ChildLayout

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Input count, output labels, and the child circuit. -/
abbrev ChildCode := (ℕ × LabelList) × RowCode
abbrev Siblings := ChildCode × ChildCode × ChildCode
abbrev JoinData := (ℕ × RankData) × Siblings

def encChildCode := encProd (encProd encUnary encLabels) encRowCode
def encSiblings := encProd encChildCode (encProd encChildCode encChildCode)
def encJoinData := encProd (encProd encUnary encRankData) encSiblings

def siblingRows (ys ds : LabelList) (w : Siblings) :=
  let k := w.1.1.2.length
  let data : LabelTables := ((ys,ds),w.1.1.2,w.2.1.1.2,w.2.2.1.2)
  branchRows ys.length ds.length k w.2.1.1.1 w.2.2.1.1 w.1.2 w.2.1.2 w.2.2.2 ++ shuffleRows data

def groupRows (data : RankData) (w : Siblings) :=
  siblingRows (subsetTable data.1.1 data.1.2) data.2 w ++ repeatRows w.1.1.2.length (packRanks data)

def joinRows (z : JoinData) := repeatRows z.1.1 (groupRows z.1.2 z.2)

end Front
