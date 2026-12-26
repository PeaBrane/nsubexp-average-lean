import Front.RawProgram
import Front.LeafCompiler

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem rawLeafEntry_time :
    ComputableInPolyTime (fun z : Bool × TermLabel => (false, [(z.2.1, 0, z.2.2)]))
      (encProd encBool encTermLabel) encRawProduct := by
  have t := snd encBool encTermLabel
  unfold encTermLabel at t
  have slot := t.fst'.prod ((const (encOut := encNat) 0).prod t.snd')
  have slots := ComputableInPolyTime.mapWith (fst encRawSlot encBool) slot (const [false])
  exact (const (encOut := encBool) false).prod slots

theorem rawLeaf_time : ComputableInPolyTime rawLeaf encLeafData encRawTable := by
  have data := tabulateLeaf_time
  unfold encLeafInput at data
  exact ComputableInPolyTime.mapWith rawLeafEntry_time (const false) data.fst'.fst'

theorem rawFlatten_time :
    ComputableInPolyTime (fun z : Bool × RawTable => rawFlatten z.1 z.2)
      (encProd encBool encRawTable) encRawProduct := by
  have mask := fst encBool (encList encRawProduct)
  have xs := snd encBool (encList encRawProduct)
  have item := snd encBool encRawProduct
  unfold encRawProduct at item
  have either : ComputableInPolyTime (fun b : Bool × Bool => b.1 || b.2)
      (encProd encBool encBool) encBool := of_finite _
  have test := either.comp (mask.prod (anyWith item.fst' mask xs))
  have slots := flatMapWith item.snd' mask xs
  exact ComputableInPolyTime.ite test (const (true, []))
    ((const (encOut := encBool) false).prod slots)

theorem rawExpand_time {A : Type} {v : A ↪ List Bool} {f : A → RawSlot → RawProduct}
    (hf : ComputableInPolyTime (fun z : A × RawSlot => f z.1 z.2)
      (encProd v encRawSlot) encRawProduct) :
    ComputableInPolyTime (fun z : A × RawProduct => rawExpand (f z.1) z.2)
      (encProd v encRawProduct) encRawProduct := by
  have arg := snd v encRawProduct
  unfold encRawProduct at arg
  have table := ComputableInPolyTime.mapWith hf (fst v encRawProduct) arg.snd'
  exact rawFlatten_time.comp (arg.fst'.prod table)

end Front
