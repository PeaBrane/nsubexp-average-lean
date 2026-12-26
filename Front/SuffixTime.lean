import Front.HiddenProgram
import Front.MaskTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem suffixEntry_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × SubsetLabel => suffixEntry z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encUnary) encSubsetLabel) encSubsetLabel := by
  let e := encProd encNat (encList encNat)
  have arg := fst e encNat
  have test := decide_mem arg.snd' (binary_add' arg.fst' (snd e encNat))
  have dims := fst (encProd encUnary encUnary) encSubsetLabel
  have om := snd (encProd encUnary encUnary) encSubsetLabel
  exact filterWith test ((unary_to_binary.comp dims.fst').prod om)
    (rangeBinary_time.comp dims.snd')

theorem suffixTable_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × LabelList => suffixTable z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encUnary) encLabels) encLabels :=
  ComputableInPolyTime.mapWith suffixEntry_time (fst (encProd encUnary encUnary) encLabels)
    (snd (encProd encUnary encUnary) encLabels)

theorem taggedViews_time : ComputableInPolyTime taggedViews encLabels (encList encTermLabel) := by
  have vs : ComputableInPolyTime id encLabels (encList encSubsetLabel) := id'
  have i := snd (encList encSubsetLabel) encNat
  have view := listGetD_binary (encA := encSubsetLabel) [] (fst (encList encSubsetLabel) encNat) i
  exact ComputableInPolyTime.mapWith (i.prod view) vs (rangeBinary_time.comp (length_list' vs))

end Front
