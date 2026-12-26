import Front.SuffixTime
import Front.SideEntryTime
import Front.ShuffleTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def encOmissionInput := encProd encUnary (encProd encLabels encLabels)

theorem sideTable_time (b : Bool) :
    ComputableInPolyTime (fun z : ℕ × LabelList × LabelList => sideTable z.1 b z.2.1 z.2.2)
      encOmissionInput encLabels := by
  have l := fst encUnary (encProd encLabels encLabels)
  have data := snd encUnary (encProd encLabels encLabels)
  unfold encLabels at data
  have xs := rangeBinary_time.comp (unary_mul' l (const 2))
  exact ComputableInPolyTime.mapWith sideEntry_time ((const b).prod xs)
    (pairs_time data.fst' data.snd')

theorem jointTable_time :
    ComputableInPolyTime (fun z : ℕ × LabelList × LabelList => jointTable z.1 z.2.1 z.2.2)
      encOmissionInput encLabels := by
  have l := fst encUnary (encProd encLabels encLabels)
  have data := snd encUnary (encProd encLabels encLabels)
  have tags := taggedViews_time.comp data.snd'
  unfold encLabels at data
  have xs := rangeBinary_time.comp (unary_mul' l (const 2))
  let e := encProd encTermLabel encTermLabel
  have y := snd encSubsetLabel (encProd encSubsetLabel e)
  have pack := jointEntry_time.comp
    (((fst encSubsetLabel (encProd encSubsetLabel e)).prod y.fst').prod y.snd')
  exact ComputableInPolyTime.mapWith pack xs (pairs_time data.fst' (pairs_time tags tags))

end Front
