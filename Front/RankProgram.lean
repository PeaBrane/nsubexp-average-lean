import Front.RankCircuit

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev RankKey := RankSlot SubsetLabel
def encBank : Fin 6 ↪ List Bool :=
  ⟨fun i => encUnary i.val, fun _ _ h => Fin.ext (encUnary.injective h)⟩
def encRankKey := encProd encBank encSubsetLabel
def encRankPair := encProd encUnary encUnary

def rankKeys (ys : List SubsetLabel) : List RankKey :=
  (List.finRange 6).flatMap fun b => ys.map (b, ·)

def sweepKey (neg : Bool) (i : ℕ) : RankKey → IndexedGate RankKey :=
  rankButterfly (fun k s => decide (k ∈ s)) removeLabel neg i

def pairProgram (keys : List RankKey) (xs : List ℕ) (p : ℕ × ℕ) : RowCode :=
  [numbered keys keys (rankInit List.length p.1 p.2)] ++
    listed keys (sweepKey false) xs ++ [numbered keys keys rankMultiply] ++
    listed keys (sweepKey true) xs ++ [numbered keys keys (rankAccumulate List.length p.1)]

def rankProgram (xs : List ℕ) (ys : List SubsetLabel) : RowCode :=
  let keys := rankKeys ys
  ([numbered keys keys resetRank] ++
    (rankPairs xs.length).flatMap (pairProgram keys xs)) ++ [numbered keys ys finishRank]

def buildRanks (z : List ℕ × List ℕ) := rankProgram z.1 (subsetTable z.1 z.2)

end Front
