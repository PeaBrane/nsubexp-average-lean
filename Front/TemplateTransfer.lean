import Front.PlanTransfer
import Front.GuardTime
import Front.TemplateTime

namespace Front
open Cslib Cslib.Circuits Turing.MultiTapeTM

variable {pre : Preprocessor} {builder : TemplateBuilder} {f : ReplyInput → Bool}

/-- Resource checks allow arbitrary preprocessing output on malformed
descriptions. They leave every plan in the specification unchanged. -/
theorem transfer_of_guarded_plan (poly : ComputableInPolyTime pre encSetup encPlan)
    (reduce : ReplyTime f) (correct : AgreesOnPlans pre f) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply transfer_of_tables (batch_pipeline (guarded_generate poly) reduce)
  intro p h C off w
  obtain ⟨tree, n, ord, gen, check⟩ := correct h C off
  let e := orderedLayout ord
  have reads : generateSlots (guarded pre) (tableInput C off w) = e.stream h := by
    change expandPlan p (guardPlan ((p,off),C.code) (compilePlan pre ((p,off),C.code))) = _
    rw [gen, guardPlan_eq, expand_plan]
  dsimp only
  rw [reads, ← e.total_eq h off w]
  exact check _ (by simp [Layout.stream, e])

/-- One schedule and key order for each width serve every circuit, offset,
row and fixing. The machine that produces the template receives only the
width and a list of indices for the short words. -/
def TemplateAgreement (builder : TemplateBuilder) (f : ReplyInput → Bool) : Prop :=
  ∀ {p : ℕ} (h : Fits p), ∃ (tree : CoreSchedule p) (n : ℕ) (keys : tree.network.Key ≃ Fin n),
    builder (p, List.range (2 ^ coreBits p)) = rowTemplate h keys ∧
    ∀ (C : Circuit Boolean.signature p 1) (off : ℕ) (ys : List SignedBit),
      let e := orderedLayout (rowOrder (tree := tree) C keys)
      ys.length = e.count → (f (((p,off),C.code),ys) = true ↔ e.total h ys = 0)

theorem TemplateAgreement.agrees (ha : TemplateAgreement builder f) :
    AgreesOnPlans (prepare builder) f := by
  intro p h C off
  obtain ⟨tree, n, keys, gen, check⟩ := ha h
  refine ⟨tree, _, rowOrder (tree := tree) C keys, ?_, check C off⟩
  change rowPlan ((p,off),C.code) (builder (p,List.range (2 ^ coreBits p))) = _
  rw [gen, rowPlan_eq]

theorem transfer_of_template (poly : ComputableInPolyTime builder encWidthSetup encTemplate)
    (reduce : ReplyTime f) (correct : TemplateAgreement builder f) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 :=
  transfer_of_guarded_plan (prepare_time poly) reduce correct.agrees

end Front
