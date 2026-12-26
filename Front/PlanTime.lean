import Front.PlanShape
import Front.BatchPick
import Front.BatchInterval
import Front.BatchLocal
import Front.SetupTime

/-! Expand a shared array of recipes. The short index determines the
recipe and supplies the data for each of its outer bit positions. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem freeBits_time :
    ComputableInPolyTime (fun m : Metadata => freeBits m.1.1) encMeta encUnary := by
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have k := block_time.comp p
  have l := wordLen_time.comp p
  have sq := (unary_pow 2).comp k
  have core := unary_mul' (unary_mul' (const (2^16)) ((unary_pow 11).comp k))
    (unary_mul' (const 6) sq)
  exact unary_add' (unary_mul' k (unary_sub' l core))
    (unary_sub' (unary_sub' p sq) (unary_mul' k l))

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem recipe_index_time :
    ComputableInPolyTime (fun z : Metadata × ℕ => z.2 >>> freeBits z.1.1.1)
      (encProd encMeta encNat) encNat :=
  binary_shiftRight' (snd encMeta encNat)
    (unary_to_binary.comp (freeBits_time.comp (fst encMeta encNat)))

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem fixing_index_time :
    ComputableInPolyTime (fun z : Metadata × ℕ => z.2 % 2 ^ freeBits z.1.1.1)
      (encProd encMeta encNat) encNat :=
  binary_mod_two_pow (snd encMeta encNat) (freeBits_time.comp (fst encMeta encNat))

theorem batch_expand {xs : TableInput → List ℕ} {rs : TableInput → List Recipe}
    (ix : Batch encNat xs) (tab : Batch encRecipe rs) :
    Batch encSlot (fun v => (xs v).map (instantiate (freeBits v.1.1.1) (rs v))) := by
  have low := ix.withMeta fixing_index_time
  have high := ix.withMeta recipe_index_time
  have select := tab.pick high padRecipe
  simp only [List.map_map, Function.comp_def] at select
  have both := Batch.pair (xs := xs)
    (f := fun v i => i % 2 ^ freeBits v.1.1.1)
    (g := fun v i => (rs v).getD (i >>> freeBits v.1.1.1) padRecipe) low select
  have reply := both.localMap runRecipe_time
  simp only [List.map_map, Function.comp_def] at reply
  exact reply

def encPlan := encProd encNat (encList encRecipe)
abbrev Preprocessor := Metadata × List ℕ → Plan
def compilePlan (f : Preprocessor) (m : Metadata) := f (coreSetup m)
def generateSlots (f : Preprocessor) (v : TableInput) := expandPlan v.1.1.1 (compilePlan f v.1)

/-- The cost of generating the full stream reduces to the polynomial bound
on a single preprocessing step. The table can be much longer than a record. -/
theorem generateSlots_time {f : Preprocessor}
    (poly : ComputableInPolyTime f encSetup encPlan)
    (shape : ∀ m, FitsPlan m (compilePlan f m)) :
    Batch encSlot (generateSlots f) := by
  unfold encPlan at poly
  have total : FromTable encNat (fun v => (compilePlan f v.1).1) :=
    table_setup poly.fst'
  have rows : Batch encRecipe (fun v => (compilePlan f v.1).2) :=
    ⟨table_setup poly.snd', plan_narrow shape⟩
  exact batch_expand (batch_interval total (plan_count shape)) rows

end Front
