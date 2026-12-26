import Front.MaskListTime
import Front.TestSelectorTime
import Front.TakeBinary
import Front.TemplateTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem rangeBinary_time : ComputableInPolyTime List.range encUnary (encList encNat) := by
  have mapped : ComputableInPolyTime (fun n : ℕ ↦ (List.range n).map id)
      encUnary (encList encNat) :=
    ComputableInPolyTime.mapWith (unary_to_binary.comp (snd encUnary encUnary)) id'
      ComputableInPolyTime.range
  simpa only [List.map_id] using mapped

theorem buildMasks_time :
    ComputableInPolyTime (fun z : ℕ × List ℕ ↦ buildMasks z.1 z.2) encWidthSetup encLabels := by
  have a := fst encUnary (encList encNat)
  have ids := snd encUnary (encList encNat)
  have coords := rangeBinary_time.comp (unary_mul' (const 64) (unary_add' a (const 1)))
  have sets := ComputableInPolyTime.mapWith (fst encSubsetLabel encBool) coords (const [false])
  have views := scanWords_time.comp ((coords.prod ids).prod sets)
  exact ComputableInPolyTime.mapWith maskList_time coords
    (takeLabels_time views (binary_two_pow.comp a))

theorem buildSelectors_time :
    ComputableInPolyTime (fun z : (ℕ × List ℕ) × LabelList ↦ buildSelectors z.1.1 z.1.2 z.2)
      (encProd encWidthSetup encLabels) encLabels := by
  have setup := fst encWidthSetup encLabels
  unfold encWidthSetup at setup
  have width := unary_sub' (unary_mul' (const 128) (unary_add' setup.fst' (const 1))) (const 1)
  have coords := rangeBinary_time.comp (unary_add' width (const 1))
  have candidates := subsetTable_time.comp (coords.prod setup.snd')
  have valid := validSelectors_time.comp ((snd encWidthSetup encLabels).prod candidates)
  exact takeLabels_time valid (binary_two_pow.comp width)

end Front
