import Front.RankProgram

namespace Front

abbrev Triple (A B : Type) := (A ⊕ A) ⊕ B

def rowInputs (ys ds : List SubsetLabel) : List RankKey :=
  (ys.map (0, ·) ++ ys.map (1, ·)) ++ ds.map (2, ·)

def fillGate (ds : List SubsetLabel) (k : RankKey) : IndexedGate RankKey :=
  if k.1 = 1 then carry (1,k.2)
  else if k.1 = 2 ∧ k.2 ∈ ds then carry (2,k.2)
  else carry (0,k.2)

abbrev RankData := (List ℕ × List ℕ) × List SubsetLabel

def packRanks (z : RankData) : RowCode :=
  let ys := subsetTable z.1.1 z.1.2
  [numbered (rowInputs ys z.2) (rankKeys ys) (fillGate z.2)] ++
    buildRanks z.1 ++ [numbered ys z.2 carry]

variable {X : Type} [DecidableEq X] (S : Finset (Finset X))
abbrev RankSource := Triple (Finset X) ↥S

def sourceLabel (u : Finset X → SubsetLabel) : RankSource S → RankKey
  | .inl (.inl s) => (0,u s)
  | .inl (.inr s) => (1,u s)
  | .inr s => (2,u s.val)

def fillSource (k : RankSlot (Finset X)) : RankSource S :=
  if k.1 = 1 then .inl (.inr k.2)
  else if h : k.1 = 2 ∧ k.2 ∈ S then .inr ⟨k.2, h.2⟩
  else .inl (.inl k.2)

end Front
