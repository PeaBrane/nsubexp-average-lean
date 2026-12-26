import Front.OutputKeyTime
import Front.OutputSourceTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem outputInstruction_time :
    ComputableInPolyTime (fun z : ℕ × RawSlot => outputInstruction z.1 z.2)
      (encProd encUnary encRawSlot) encInstruction := by
  have p := fst encUnary encRawSlot
  have s := snd encUnary encRawSlot
  unfold encRawSlot at s
  have lt := binary_lt' (snd encNat encNat) (fst encNat encNat)
  have words := rangeBinary_time.comp (block_time.comp p)
  have i := length_list' (filterWith lt s.snd'.fst' words)
  have choice := p.prod s.fst'
  have src := outputSources_time.comp (p.prod s.snd'.snd')
  have data := (outputKeys_time.comp choice).prod (src.prod (outputBits_time.comp choice))
  exact (const (encOut := encBool) true).prod (((const (encOut := encUnary) 0).prod i).prod data)

theorem outputEntry_time :
    ComputableInPolyTime (fun z : (ℕ × RawProduct) × ℕ => outputEntry z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encRawProduct) encUnary) encInstruction := by
  have data := fst (encProd encUnary encRawProduct) encUnary
  have k := snd (encProd encUnary encRawProduct) encUnary
  unfold encRawProduct at data
  have slots := data.snd'.snd'
  have current := listGetD_binary (encA := encRawSlot) (0,0,[]) slots (unary_to_binary.comp k)
  have item := outputInstruction_time.comp (data.fst'.prod current)
  have run := ComputableInPolyTime.ite (unary_lt' k (length_list' slots))
    item (const (false,padRecipe))
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

theorem outputTemplate_time :
    ComputableInPolyTime (fun z : ℕ × RawTable => outputTemplate z.1 z.2)
      (encProd encUnary encRawTable) encTemplate := by
  have a : ComputableInPolyTime id (encProd encUnary encRawProduct)
      (encProd encUnary encRawProduct) := id'
  have indices := ComputableInPolyTime.range.comp (block_time.comp (fst encUnary encRawProduct))
  have row := ComputableInPolyTime.mapWith outputEntry_time a indices
  exact flatMapWith row (fst encUnary encRawTable) (snd encUnary (encList encRawProduct))

theorem finishResult_time :
    ComputableInPolyTime finishResult (encProd encWidthSetup encResult) encCompilation := by
  have data := fst encWidthSetup encResult
  have code := snd encWidthSetup encResult
  unfold encWidthSetup at data
  unfold encResult encChildCode at code
  exact (outputTemplate_time.comp (data.fst'.prod code.snd')).prod code.fst'.snd'

end Front
