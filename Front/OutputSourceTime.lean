import Front.OutputData
import Front.PlanTime

namespace Front
open Cslib Cslib.Encoding SumsOfProducts Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem coreLen_time : ComputableInPolyTime coreLen encUnary encUnary :=
  unary_mul' (unary_mul' (const (2^16)) ((unary_pow 11).comp block_time))
    (unary_mul' (const 6) ((unary_pow 2).comp block_time))

private theorem freeSource_time :
    ComputableInPolyTime (fun z : ℕ × ℕ ↦ (true,false,z.1 + z.2))
      (encProd encUnary encUnary) encSource :=
  (const (encOut := encBool) true).prod ((const (encOut := encBool) false).prod
    (unary_add' (fst encUnary encUnary) (snd encUnary encUnary)))

private theorem fixedSource_time :
    ComputableInPolyTime (fun z : (ℕ × SubsetLabel) × ℕ ↦
      (false,decide (z.1.1 + z.2 ∈ z.1.2),(0 : ℕ)))
      (encProd (encProd encUnary encSubsetLabel) encUnary) encSource := by
  let arg := encProd encUnary (encList encNat)
  have data := fst arg encUnary
  have pos := unary_add' data.fst' (snd arg encUnary)
  have bit := decide_mem data.snd' (unary_to_binary.comp pos)
  exact (const (encOut := encBool) false).prod (bit.prod (const (encOut := encUnary) 0))

private theorem outputWord_time :
    ComputableInPolyTime (fun z : (ℕ × SubsetLabel) × ℕ ↦ outputWord z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encSubsetLabel) encUnary) (encList encSource) := by
  have data := fst (encProd encUnary encSubsetLabel) encUnary
  have k := snd (encProd encUnary encSubsetLabel) encUnary
  have n := coreLen_time.comp data.fst'
  have r := unary_sub' (wordLen_time.comp data.fst') n
  have fixed := ComputableInPolyTime.mapWith fixedSource_time ((unary_mul' k n).prod data.snd')
    (ComputableInPolyTime.range.comp n)
  have free := ComputableInPolyTime.mapWith freeSource_time (unary_mul' k r)
    (ComputableInPolyTime.range.comp r)
  exact (listAppend encSource).comp (fixed.prod free)

theorem outputSources_time :
    ComputableInPolyTime (fun z : ℕ × SubsetLabel ↦ outputSources z.1 z.2)
      (encProd encUnary encSubsetLabel) (encList encSource) := by
  have p := fst encUnary encSubsetLabel
  have k := block_time.comp p
  have len := wordLen_time.comp p
  have r := unary_sub' len (coreLen_time.comp p)
  have extra := unary_sub' (unary_sub' p ((unary_pow 2).comp k)) (unary_mul' k len)
  have words := flatMapWith outputWord_time id' (ComputableInPolyTime.range.comp k)
  have tail := ComputableInPolyTime.mapWith freeSource_time (unary_mul' k r)
    (ComputableInPolyTime.range.comp extra)
  exact (listAppend encSource).comp (words.prod tail)

end Front
