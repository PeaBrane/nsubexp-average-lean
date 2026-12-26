import Front.RowTemplate

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def encInstruction := encProd encBool encRecipe
def encTemplate := encList encInstruction
def encWidthSetup := encProd encUnary (encList encNat)
abbrev TemplateBuilder := ℕ × List ℕ → List Instruction

def prepare (builder : TemplateBuilder) : Preprocessor :=
  fun z => rowPlan z.1 (builder (z.1.1.1,z.2))

theorem stamp_time :
    ComputableInPolyTime (fun z : ℕ × Instruction => stamp z.1 z.2)
      (encProd encUnary encInstruction) encRecipe := by
  have row := fst encUnary encInstruction
  have item := snd encUnary encInstruction
  unfold encInstruction at item
  have r := item.snd'
  unfold encRecipe at r
  exact ComputableInPolyTime.ite item.fst'
    ((row.prod r.fst'.snd').prod r.snd') (const padRecipe)

theorem stampRow_time :
    ComputableInPolyTime (fun z : List Instruction × ℕ => z.1.map (stamp z.2))
      (encProd encTemplate encUnary) (encList encRecipe) :=
  ComputableInPolyTime.mapWith stamp_time (snd encTemplate encUnary) (fst encTemplate encUnary)

theorem rowCount_time : ComputableInPolyTime rowCount encMeta encUnary := by
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have code := snd (encProd encUnary encUnary) Circuits.Boolean.encCode
  exact unary_add' (unary_add' p (length_list' code.fst')) (const 1)

theorem prepare_time {builder : TemplateBuilder}
    (poly : ComputableInPolyTime builder encWidthSetup encTemplate) :
    ComputableInPolyTime (prepare builder) encSetup encPlan := by
  have inputMeta := fst encMeta (encList encNat)
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have table := poly.comp ((p.comp inputMeta).prod (snd encMeta (encList encNat)))
  have rows := rowCount_time.comp inputMeta
  have count := binary_mul' (unary_to_binary.comp (unary_mul' rows (length_list' table)))
    (binary_two_pow.comp (freeBits_time.comp inputMeta))
  exact count.prod (flatMapWith stampRow_time table (ComputableInPolyTime.range.comp rows))

end Front
