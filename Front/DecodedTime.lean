import Front.DecodedRows
import Front.DecodeTime
import Front.SuffixTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev RowDimensions := (ℕ × ℕ) × ℕ
def encDims := encProd (encProd encUnary encUnary) encUnary

theorem groupIDs_time :
    ComputableInPolyTime (fun z : RowDimensions × List ℕ => groupIDs z.1.1.1 z.1.2 z.2)
      (encProd encDims (encList encNat)) (encList encNat) := by
  have dims := fst encDims (encList encNat)
  unfold encDims at dims
  have width := unary_mul' (unary_sub' dims.fst'.fst' (const 1)) dims.snd'
  have lt := binary_lt' (snd encNat encNat) (fst encNat encNat)
  exact filterWith lt (binary_two_pow.comp width) (snd encDims (encList encNat))

theorem decodedRows_time :
    ComputableInPolyTime (fun z : (RowDimensions × List ℕ) × LabelList × LabelList =>
      decodedRows z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2.1 z.2.2)
      (encProd (encProd encDims (encList encNat)) (encProd encLabels encLabels)) encLabels := by
  let e := encProd encDims (encList encNat)
  have setup := fst e (encProd encLabels encLabels)
  have lists := snd e (encProd encLabels encLabels)
  have gs := groupIDs_time.comp setup
  have vs := taggedViews_time.comp lists.snd'
  unfold encLabels at lists
  have rows := pairs_time gs (pairs_time lists.fst' vs)
  let entry := encProd encNat (encProd encSubsetLabel encTermLabel)
  have dims := fst encDims entry
  unfold encDims at dims
  have q := unary_to_binary.comp dims.snd'
  have l := unary_to_binary.comp (unary_sub' dims.fst'.snd' dims.snd')
  have decode := decodedLabel_time.comp (dims.fst'.prod ((q.prod l).prod (snd encDims entry)))
  exact ComputableInPolyTime.mapWith decode setup.fst' rows

end Front
