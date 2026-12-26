import Front.PointProgram

namespace Front

def groupIDs (m q : ℕ) (ids : List ℕ) :=
  ids.filter fun i => decide (i < 2 ^ ((m-1)*q))

def decodedRows (m n q : ℕ) (ids : List ℕ) (pts vs : LabelList) :=
  let gs := groupIDs m q ids
  (pairs gs (pairs pts (taggedViews vs))).map fun t => decodedLabel m n ((q,n-q),t)

end Front
