import Front.LeafTable
import Front.TermTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem subsetRow_time :
    ComputableInPolyTime (fun z : List ℕ × ℕ ↦ z.1.filter fun k ↦ z.2.testBit k)
      (encProd (encList encNat) encNat) encSubsetLabel :=
  filterWith (binary_testBit_binary (fst encNat encNat) (snd encNat encNat))
    (snd (encList encNat) encNat) (fst (encList encNat) encNat)

theorem subsetTable_time :
    ComputableInPolyTime (fun z : List ℕ × List ℕ ↦ subsetTable z.1 z.2)
      (encProd (encList encNat) (encList encNat)) (encList encSubsetLabel) := by
  have coords := fst (encList encNat) (encList encNat)
  have ids := snd (encList encNat) (encList encNat)
  have limit := binary_two_pow.comp (length_list' coords)
  have test := binary_lt' (snd encNat encNat) (fst encNat encNat)
  exact ComputableInPolyTime.mapWith subsetRow_time coords (filterWith test limit ids)

theorem visiblePair_time :
    ComputableInPolyTime (fun z : TermLabel × SubsetLabel ↦ visiblePair z.1 z.2)
      (encProd encTermLabel encSubsetLabel) encBool := by
  have term := fst encTermLabel encSubsetLabel
  unfold encTermLabel at term
  have test := decide_mem (fst (encList encNat) encNat) (snd (encList encNat) encNat)
  exact bool_not.comp (anyWith test term.snd' (snd encTermLabel encSubsetLabel))

private theorem termRow_time :
    ComputableInPolyTime (fun z : List SubsetLabel × TermLabel ↦
      (z.1.filter (visiblePair z.2)).map fun s ↦ (z.2.1, s))
      (encProd (encList encSubsetLabel) encTermLabel) (encList encTermLabel) := by
  have term := snd (encList encSubsetLabel) encTermLabel
  have kept := filterWith visiblePair_time term (fst (encList encSubsetLabel) encTermLabel)
  unfold encTermLabel at term
  have pair : ComputableInPolyTime id (encProd encNat encSubsetLabel) encTermLabel := id'
  exact ComputableInPolyTime.mapWith pair term.fst' kept

theorem termTable_time :
    ComputableInPolyTime (fun z : List TermLabel × List SubsetLabel ↦ termTable z.1 z.2)
      (encProd (encList encTermLabel) (encList encSubsetLabel)) (encList encTermLabel) :=
  flatMapWith termRow_time (snd (encList encTermLabel) (encList encSubsetLabel))
    (fst (encList encTermLabel) (encList encSubsetLabel))

theorem tabulateLeaf_time : ComputableInPolyTime tabulateLeaf encLeafData encLeafInput := by
  have coords := fst (encList encNat) (encProd (encList encTermLabel) (encList encNat))
  have rest := snd (encList encNat) (encProd (encList encTermLabel) (encList encNat))
  have outs := subsetTable_time.comp (coords.prod rest.snd')
  have terms := termTable_time.comp (rest.fst'.prod outs)
  exact (terms.prod outs).prod (coords.prod (length_list' coords))

end Front
