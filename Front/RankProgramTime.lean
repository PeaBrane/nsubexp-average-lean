import Front.RankGateTime
import Front.RankKeys

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

abbrev PairInput := (List RankKey × List ℕ) × ℕ × ℕ
def encPairInput := encProd (encProd (encList encRankKey) (encList encNat)) encRankPair

theorem pairProgram_time :
    ComputableInPolyTime (fun z : PairInput => pairProgram z.1.1 z.1.2 z.2)
      encPairInput encRowCode := by
  let a := encProd (encList encRankKey) (encList encNat)
  have keys := (fst a encRankPair).fst'
  have xs := (fst a encRankPair).snd'
  have pair := snd a encRankPair
  have arg := fst encPairInput encRankKey
  have item := snd encPairInput encRankKey
  have init := numbered_time (g := fun z : PairInput => rankInit List.length z.2.1 z.2.2)
    keys keys (rankInit_time.comp ((pair.comp arg).prod item))
  have mul := numbered_time (g := fun _ => rankMultiply) keys keys (rankMultiply_time.comp item)
  unfold encRankPair at pair
  have add := numbered_time (g := fun z : PairInput => rankAccumulate List.length z.2.1)
    keys keys (rankAccumulate_time.comp ((pair.fst'.comp arg).prod item))
  have move (neg : Bool) := listed_time (g := fun _ => sweepKey neg) keys xs
    ((sweepKey_time neg).comp ((fst (encProd encPairInput encNat) encRankKey).snd'.prod
      (snd (encProd encPairInput encNat) encRankKey)))
  exact appendRows_time (appendRows_time (appendRows_time (appendRows_time
    (singletonRow_time init) (move false)) (singletonRow_time mul)) (move true))
      (singletonRow_time add)

theorem rankProgram_time :
    ComputableInPolyTime (fun z : List ℕ × List SubsetLabel => rankProgram z.1 z.2)
      (encProd (encList encNat) (encList encSubsetLabel)) encRowCode := by
  let e := encProd (encList encNat) (encList encSubsetLabel)
  have xs := fst (encList encNat) (encList encSubsetLabel)
  have ys := snd (encList encNat) (encList encSubsetLabel)
  have keys := rankKeys_time.comp ys
  have init := numbered_time (g := fun _ => resetRank) keys keys
    (resetRank_time.comp (snd e encRankKey))
  have out := numbered_time (g := fun _ => finishRank) keys ys
    (finishRank_time.comp (snd e encSubsetLabel))
  have mid := flatMapWith pairProgram_time (keys.prod xs) (rankPairs_time.comp (length_list' xs))
  exact appendRows_time (appendRows_time (singletonRow_time init) mid) (singletonRow_time out)

def encRankInput := encProd (encList encNat) (encList encNat)

theorem buildRanks_time : ComputableInPolyTime buildRanks encRankInput encRowCode :=
  rankProgram_time.comp ((fst (encList encNat) (encList encNat)).prod subsetTable_time)

end Front
