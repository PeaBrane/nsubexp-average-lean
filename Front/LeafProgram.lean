import Front.ListLayer

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev SubsetLabel := List ℕ
abbrev TermLabel := ℕ × SubsetLabel
abbrev LeafInput := (List TermLabel × List SubsetLabel) × (List ℕ × ℕ)

def encSubsetLabel := encList encNat
def encTermLabel := encProd encNat encSubsetLabel
def encLeafInput := encProd (encProd (encList encTermLabel) (encList encSubsetLabel))
  (encProd (encList encNat) encUnary)

def removeLabel (i : ℕ) (s : SubsetLabel) := s.filter fun j => decide (j ≠ i)

def subTerm (i : ℕ) (a : TermLabel) : IndexedGate TermLabel :=
  if i ∈ a.2 then ((true,false), a, a.1, removeLabel i a.2)
  else ((false,false), a, a)

def addSubset (i : ℕ) (s : SubsetLabel) : IndexedGate SubsetLabel :=
  if i ∈ s then ((false,true), s, removeLabel i s)
  else ((false,false), s, s)

def leafProgram (z : LeafInput) : RowCode :=
  let keys := z.1.1
  let outs := z.1.2
  let xs := z.2.1
  let zero := keys.getD 0 (0,[])
  (listed keys subTerm xs ++ listTotals Prod.snd keys outs zero z.2.2) ++
    listed outs addSubset xs.reverse

end Front
