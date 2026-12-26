import Front.GreedySerial

namespace Front

def copyIndex (i : ℕ) (b : Bool) := i * 2 + (if b then 1 else 0)

def maskList (coords bits : SubsetLabel) : SubsetLabel :=
  coords.map fun i => copyIndex i (decide (i ∈ bits))

def hitMask (x y s : SubsetLabel) : Bool :=
  decide (x = y) || s.any (fun i => decide (i ∈ y) && !(decide (i ∈ x)))

def testSelector (ms : LabelList) (s : SubsetLabel) : Bool :=
  (pairs ms ms).all fun p => hitMask p.1 p.2 s

def validSelectors (ms candidates : LabelList) :=
  candidates.filter (testSelector ms)

def scanWords (coords ids : List ℕ) (sets : LabelList) :=
  chooseViews sets (subsetTable coords ids)

def buildMasks (a : ℕ) (ids : List ℕ) :=
  let coords := List.range (64 * (a+1))
  ((scanWords coords ids [coords]).take (2^a)).map (maskList coords)

def buildSelectors (a : ℕ) (ids : List ℕ) (ms : LabelList) :=
  let candidates := subsetTable (List.range (prefixWidth a + 1)) ids
  (validSelectors ms candidates).take (2 ^ prefixWidth a)

end Front
