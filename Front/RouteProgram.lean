import Front.MaskProgram
import Front.RankPackSpec

namespace Front

abbrev RouteInput := ((ℕ × List ℕ) × ℕ) × LabelList
abbrev RouteTables := RankData × LabelList × LabelList

def buildOrientations (l : ℕ) (ids : List ℕ) (sets sels : LabelList) :=
  (scanWords (List.range l) ids sets).take sels.length

/-- In addition to the rank tables used at the join, return the mask
and orientation lists used to form the children of a node. -/
def buildRoute (z : RouteInput) : RouteTables :=
  let a := z.1.1.1
  let ids := z.1.1.2
  let ms := buildMasks a ids
  let ss := buildSelectors a ids ms
  (((List.range (prefixWidth a + 1), ids), ss), ms, buildOrientations z.1.2 ids z.2 ss)

end Front
