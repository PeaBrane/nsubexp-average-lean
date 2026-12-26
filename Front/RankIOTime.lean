import Front.RankIO
import Front.RankProgramTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def encRankData := encProd encRankInput (encList encSubsetLabel)

private theorem rowInputs_time {ys ds : RankData → List SubsetLabel}
    (hy : ComputableInPolyTime ys encRankData (encList encSubsetLabel))
    (hd : ComputableInPolyTime ds encRankData (encList encSubsetLabel)) :
    ComputableInPolyTime (fun z ↦ rowInputs (ys z) (ds z)) encRankData (encList encRankKey) := by
  have pair : ComputableInPolyTime id (encProd encBank encSubsetLabel) encRankKey := id'
  have row (b : Fin 6) {s : RankData → List SubsetLabel}
      (hs : ComputableInPolyTime s encRankData (encList encSubsetLabel)) :
      ComputableInPolyTime (fun z ↦ (s z).map (b, ·)) encRankData (encList encRankKey) :=
    ComputableInPolyTime.mapWith pair (const b) hs
  have sides := (listAppend encRankKey).comp ((row 0 hy).prod (row 1 hy))
  exact (listAppend encRankKey).comp (sides.prod (row 2 hd))

private theorem copyIndex_time {X A : Type} {e : X ↪ List Bool} {a : A ↪ List Bool} {f : X → A}
    (hf : ComputableInPolyTime f e a) :
    ComputableInPolyTime (fun x ↦ carry (f x)) e (encIndexGate a) :=
  (const (encOut := encPairBit) (false, false)).prod (hf.prod hf)

private theorem fillGate_time :
    ComputableInPolyTime (fun z : RankData × RankKey ↦ fillGate z.1.2 z.2)
      (encProd encRankData encRankKey) (encIndexGate encRankKey) := by
  have key := snd encRankData encRankKey
  unfold encRankKey at key
  have ds := (snd encRankInput (encList encSubsetLabel)).comp (fst encRankData encRankKey)
  have keep (b : Fin 6) := copyIndex_time ((const (encOut := encBank) b).prod key.snd')
  have both : ComputableInPolyTime (fun t : Bool × Bool ↦ t.1 && t.2)
      (encProd encBool encBool) encBool := of_finite _
  have extra := both.comp ((key.fst'.decide_eq' (const 2)).prod (decide_mem ds key.snd'))
  have run := ComputableInPolyTime.ite (key.fst'.decide_eq' (const 1)) (keep 1)
    (ComputableInPolyTime.ite extra (keep 2) (keep 0))
  simp only [Function.comp_def, ← Bool.decide_and, decide_eq_true_eq] at run
  exact run

theorem packRanks_time : ComputableInPolyTime packRanks encRankData encRowCode := by
  have arg := fst encRankInput (encList encSubsetLabel)
  have ds := snd encRankInput (encList encSubsetLabel)
  have ys := subsetTable_time.comp arg
  have init := numbered_time (g := fun z : RankData ↦ fillGate z.2)
    (rowInputs_time ys ds) (rankKeys_time.comp ys) fillGate_time
  have out := numbered_time (g := fun _ ↦ carry) ys ds
    (copyIndex_time (snd encRankData encSubsetLabel))
  exact appendRows_time (appendRows_time (singletonRow_time init) (buildRanks_time.comp arg))
    (singletonRow_time out)

end Front
