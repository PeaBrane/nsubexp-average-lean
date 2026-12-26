import Front.ChildLayout

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem pairs_time {X A B : Type} {x : X ↪ List Bool} {a : A ↪ List Bool} {b : B ↪ List Bool}
    {u : X → List A} {v : X → List B} (hu : ComputableInPolyTime u x (encList a))
    (hv : ComputableInPolyTime v x (encList b)) :
    ComputableInPolyTime (fun z ↦ pairs (u z) (v z)) x (encList (encProd a b)) := by
  have pair : ComputableInPolyTime id (encProd a b) (encProd a b) := id'
  have row : ComputableInPolyTime (fun z : List B × A ↦ z.1.map (z.2, ·))
      (encProd (encList b) a) (encList (encProd a b)) :=
    ComputableInPolyTime.mapWith pair (snd (encList b) a) (fst (encList b) a)
  exact flatMapWith row hv hu

private theorem swapCarry_time :
    ComputableInPolyTime (fun z : LabelTables × (SubsetLabel × RankKey) ↦ carry z.2.swap)
      (encProd encLabelTables (encProd encSubsetLabel encRankKey))
      (encIndexGate encTableLabel) := by
  have key := snd encLabelTables (encProd encSubsetLabel encRankKey)
  have back := key.snd'.prod key.fst'
  exact (const (encOut := encPairBit) (false, false)).prod (back.prod back)

theorem shuffleRows_time : ComputableInPolyTime shuffleRows encLabelTables encRowCode := by
  have data : ComputableInPolyTime id encLabelTables encLabelTables := id'
  unfold encLabelTables encLabels at data
  have keys := data.fst'
  have pts := data.snd'
  have pair : ComputableInPolyTime id (encProd encBank encSubsetLabel) encRankKey := id'
  have tag (b : Fin 6) {f : LabelTables → LabelList}
      (hf : ComputableInPolyTime f encLabelTables encLabels) :
      ComputableInPolyTime (fun z ↦ (f z).map (b, ·)) encLabelTables (encList encRankKey) :=
    ComputableInPolyTime.mapWith pair (const b) hf
  have left := tag 0 keys.fst'
  have right := tag 1 keys.fst'
  have diag := tag 2 keys.snd'
  have sides := (listAppend encTableLabel).comp
    ((pairs_time left pts.fst').prod (pairs_time right pts.snd'.fst'))
  have src : ComputableInPolyTime fromRows encLabelTables (encList encTableLabel) :=
    (listAppend encTableLabel).comp (sides.prod (pairs_time diag pts.snd'.snd'))
  have both := (listAppend encRankKey).comp (left.prod right)
  have dst : ComputableInPolyTime toRows encLabelTables
      (encList (encProd encSubsetLabel encRankKey)) :=
    pairs_time pts.fst' ((listAppend encRankKey).comp (both.prod diag))
  exact singletonRow_time (numbered_time
    (g := fun (_ : LabelTables) (b : SubsetLabel × RankKey) ↦ carry b.swap) src dst swapCarry_time)

end Front
