import Front.MergeTime
import Front.JoinTime
import Front.LeafCompiler

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem childLeaf_time : ComputableInPolyTime childLeaf encLeafData encChildCode := by
  have data := tabulateLeaf_time
  unfold encLeafInput at data
  exact ((length_list' data.fst'.fst').prod data.fst'.snd').prod buildLeaf_time

theorem childMerge_time :
    ComputableInPolyTime childMerge (encProd encMergeMeta encSiblings) encChildCode := by
  have h := fst encMergeMeta encSiblings
  have w := snd encMergeMeta encSiblings
  have setup := (metaDims_time.comp h).prod (metaIDs_time.comp h)
  have g := length_list' (metaGroups_time.comp h)
  have masks := metaMasks_time.comp h
  unfold encLabels at masks
  have m := length_list' masks
  unfold encMergeMeta encRouteTables at h
  have ranks := h.snd'.fst'
  have rows := joinRows_time.comp ((g.prod ranks).prod w)
  unfold encRankData at ranks
  have t := length_list' ranks.snd'
  unfold encSiblings encChildCode at w
  have left := unary_mul' m w.fst'.fst'.fst'
  have right := unary_mul' m w.snd'.fst'.fst'.fst'
  have diag := unary_mul' t w.snd'.snd'.fst'.fst'
  have count := unary_mul' g (unary_add' (unary_add' left right) diag)
  have labels := decodedRows_time.comp (setup.prod (w.fst'.fst'.snd'.prod h.snd'.snd'.snd'))
  exact (count.prod labels).prod rows

end Front
