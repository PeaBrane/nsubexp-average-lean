import Front.RawBranch

namespace Front

def maskPart (side : Bool) (mask xs : SubsetLabel) :=
  xs.filter fun i => decide (i ∈ mask) != side

def sideAccept (side : Bool) (mask sel target : SubsetLabel) :=
  decide (maskPart side mask sel = target)

def jointAccept (mask left right target : SubsetLabel) :=
  (decide (maskPart false mask left = maskPart false mask target) &&
   decide (maskPart true mask right = maskPart true mask target)) &&
   decide (left ≠ right)

def selectorAt (h : MergeMeta) (s : ℕ) := h.2.1.2.getD s []
def maskAt (h : MergeMeta) (j : ℕ) := h.2.2.1.getD j []
def viewAt (h : MergeMeta) (s : ℕ) := h.2.2.2.getD s []

def liftSlot (z : BranchArgs) (x : RawSlot) (b : Bool) (j s : ℕ) : RawSlot :=
  let h := z.1.1
  let dims := metaDims h
  let q := dims.2
  (j,copyIndex x.2.1 b,decodedLabel dims.1.1 dims.1.2
    ((q,dims.1.2-q),z.1.2,x.2.2,s,viewAt h s))

def branchStep : RawStep := fun z x =>
  let h := z.1.1
  let q := (metaDims h).2
  let high := x.1 >>> q
  let low := x.1 % 2^q
  let target := z.2.2
  if z.2.1.1 then
    let j := high >>> q
    let t := high % 2^q
    if jointAccept (maskAt h j) (selectorAt h t) (selectorAt h low) target then
      .reads [liftSlot z x false j t, liftSlot z x true j low]
    else .masked
  else
    let b := z.2.1.2
    if sideAccept b (maskAt h high) (selectorAt h low) target then
      .reads [liftSlot z x b high low]
    else .masked

end Front
