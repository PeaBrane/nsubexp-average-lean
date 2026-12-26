import Front.RouteProgram
import Front.JoinOrders

namespace Front

def suffixEntry (h l : ℕ) (om : SubsetLabel) : SubsetLabel :=
  (List.range l).filter fun i => decide (h + i ∈ om)

def suffixTable (h l : ℕ) (oms : LabelList) := oms.map (suffixEntry h l)

def sideEntry (b : Bool) (xs om v : SubsetLabel) : SubsetLabel :=
  xs.filter fun i =>
    let j := i >>> 1
    let bit := decide (j ∈ v)
    decide (j ∈ om) && (i.testBit 0 == (if b then !bit else bit))

def taggedViews (vs : LabelList) : List TermLabel :=
  (List.range vs.length).map fun i => (i, vs.getD i [])

def jointEntry (xs om : SubsetLabel) (v w : TermLabel) : SubsetLabel :=
  if v.1 = w.1 then xs
  else sideEntry true (sideEntry false xs om v.2) om w.2

def sideTable (l : ℕ) (b : Bool) (oms vs : LabelList) :=
  (pairs oms vs).map fun z => sideEntry b (List.range (l*2)) z.1 z.2

def jointTable (l : ℕ) (oms vs : LabelList) :=
  let tags := taggedViews vs
  (pairs oms (pairs tags tags)).map fun z => jointEntry (List.range (l*2)) z.1 z.2.1 z.2.2

end Front
