import Front.PlanGuard

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem countLimit_time : ComputableInPolyTime countLimit encMeta encNat := by
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have bits := unary_sub' p ((unary_pow 2).comp (block_time.comp p))
  have w := unary_add' (encoding_length encMeta) (const 2)
  exact binary_mul' (binary_add' (binary_two_pow.comp bits) (const 1))
    (unary_to_binary.comp ((unary_pow 5).comp w))

theorem guardRecipe_time :
    ComputableInPolyTime (fun z : Metadata × Recipe => guardRecipe z.1 z.2)
      (encProd encMeta encRecipe) encRecipe := by
  have w := unary_add' (encoding_length encMeta) (const 2)
  have bound := unary_mul' (const 128) ((unary_pow 2).comp w)
  have r := snd encMeta encRecipe
  have test := unary_lt' (bound.comp (fst encMeta encRecipe)) ((encoding_length encRecipe).comp r)
  have step := ComputableInPolyTime.ite test (const padRecipe) r
  simp only [Function.comp_def, decide_eq_true_eq] at step
  exact step

theorem guarded_time {pre : Preprocessor}
    (poly : ComputableInPolyTime pre encSetup encPlan) :
    ComputableInPolyTime (guarded pre) encSetup encPlan := by
  have m := fst encMeta (encList encNat)
  unfold encPlan at poly
  have test := binary_lt' (countLimit_time.comp m) poly.fst'
  have count := ComputableInPolyTime.ite test (const 0) poly.fst'
  have out := count.prod (ComputableInPolyTime.mapWith guardRecipe_time m poly.snd')
  simp only [Function.comp_def, decide_eq_true_eq] at out
  exact out

theorem guarded_generate {pre : Preprocessor}
    (poly : ComputableInPolyTime pre encSetup encPlan) :
    Batch encSlot (generateSlots (guarded pre)) := by
  have run := guarded_time poly
  unfold encPlan at run
  have total : FromTable encNat (fun v => (compilePlan (guarded pre) v.1).1) :=
    table_setup run.fst'
  have rows : Batch encRecipe (fun v => (compilePlan (guarded pre) v.1).2) :=
    ⟨table_setup run.snd', guardPlan_narrow (compilePlan pre)⟩
  exact batch_expand (batch_interval total (guardPlan_count (compilePlan pre))) rows

end Front
