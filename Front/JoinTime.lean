import Front.BranchTime
import Front.ShuffleTime
import Front.JoinProgram

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem siblingRows_time :
    ComputableInPolyTime (fun z : (LabelList × LabelList) × Siblings => siblingRows z.1.1 z.1.2 z.2)
      (encProd (encProd encLabels encLabels) encSiblings) encRowCode := by
  have sets := fst (encProd encLabels encLabels) encSiblings
  have w := snd (encProd encLabels encLabels) encSiblings
  unfold encSiblings encChildCode encLabels at w
  have l := w.fst'
  have r := w.snd'.fst'
  have s := w.snd'.snd'
  have pts := l.fst'.snd'.prod (r.fst'.snd'.prod s.fst'.snd')
  have move := shuffleRows_time.comp (sets.prod pts)
  unfold encLabels at sets
  have run := branchRows_time (length_list' sets.fst') (length_list' sets.snd')
    (length_list' l.fst'.snd') r.fst'.fst' s.fst'.fst' l.snd' r.snd' s.snd'
  exact appendRows_time run move

theorem groupRows_time :
    ComputableInPolyTime (fun z : RankData × Siblings => groupRows z.1 z.2)
      (encProd encRankData encSiblings) encRowCode := by
  have data := fst encRankData encSiblings
  have w := snd encRankData encSiblings
  have ranks := packRanks_time.comp data
  unfold encRankData at data
  have args := (subsetTable_time.comp data.fst').prod data.snd'
  have start := siblingRows_time.comp (args.prod w)
  unfold encSiblings encChildCode encLabels at w
  have count := length_list' w.fst'.fst'.snd'
  exact appendRows_time start (repeatRows_time.comp (count.prod ranks))

theorem joinRows_time : ComputableInPolyTime joinRows encJoinData encRowCode := by
  have data := fst (encProd encUnary encRankData) encSiblings
  have w := snd (encProd encUnary encRankData) encSiblings
  exact repeatRows_time.comp (data.fst'.prod (groupRows_time.comp (data.snd'.prod w)))

end Front
