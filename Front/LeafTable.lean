import Front.SubsetLabel

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- A finite scan of the indices supplied to the generator, in order. -/
def subsetTable (coords ids : List ℕ) : List SubsetLabel :=
  (ids.filter fun i => decide (i < 2 ^ coords.length)).map fun i =>
    coords.filter fun k => i.testBit k

/-- Omission lists specify the inputs that can occur for each summand. -/
def visiblePair (a : TermLabel) (s : SubsetLabel) : Bool :=
  !(s.any fun i => decide (i ∈ a.2))

def termTable (omissions : List TermLabel) (outs : List SubsetLabel) : List TermLabel :=
  omissions.flatMap fun a => (outs.filter (visiblePair a)).map (fun s => (a.1, s))

abbrev LeafData := List ℕ × List TermLabel × List ℕ
def encLeafData := encProd (encList encNat) (encProd (encList encTermLabel) (encList encNat))

def tabulateLeaf (z : LeafData) : LeafInput :=
  let outs := subsetTable z.1 z.2.2
  ((termTable z.2.1 outs, outs), z.1, z.1.length)

def buildLeaf (z : LeafData) := leafProgram (tabulateLeaf z)

end Front
