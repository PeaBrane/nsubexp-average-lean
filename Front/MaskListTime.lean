import Front.MaskProgram
import Front.LeafTableTime
import Front.RankProgramTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem maskList_time :
    ComputableInPolyTime (fun z : SubsetLabel × SubsetLabel => maskList z.1 z.2)
      (encProd encSubsetLabel encSubsetLabel) encSubsetLabel := by
  have i := snd (encList encNat) encNat
  have test := decide_mem (fst (encList encNat) encNat) i
  have bit := ComputableInPolyTime.ite (encMid := encNat) test (const 1) (const 0)
  have entry := binary_add' (binary_mul' i (const 2)) bit
  exact ComputableInPolyTime.mapWith entry (snd encSubsetLabel encSubsetLabel)
    (fst encSubsetLabel encSubsetLabel)

theorem scanWords_time :
    ComputableInPolyTime (fun z : (List ℕ × List ℕ) × LabelList => scanWords z.1.1 z.1.2 z.2)
      (encProd encRankInput encLabels) encLabels :=
  chooseViews_time.comp ((snd encRankInput encLabels).prod
    (subsetTable_time.comp (fst encRankInput encLabels)))

end Front
