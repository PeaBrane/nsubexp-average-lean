import Front.PlanTime

namespace Front
open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- Both stages use the same order. Neither stage needs to see the witness tape
to determine the order or the number of positions. -/
def AgreesOnPlans (pre : Preprocessor) (f : ReplyInput → Bool) : Prop :=
  ∀ {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1) (off : ℕ),
    ∃ (tree : CoreSchedule p) (n : ℕ) (ord : PatternPos tree C ≃ Fin n),
      compilePlan pre ((p,off),C.code) = plan ord h ∧
      ∀ ys : List SignedBit, ys.length = (orderedLayout ord).count →
        (f (((p,off),C.code),ys) = true ↔ (orderedLayout ord).total h ys = 0)

theorem transfer_of_plan {pre : Preprocessor} {f : ReplyInput → Bool}
    (poly : ComputableInPolyTime pre encSetup encPlan)
    (shape : ∀ m, FitsPlan m (compilePlan pre m))
    (reduce : ReplyTime f) (correct : AgreesOnPlans pre f) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply transfer_of_stream (generateSlots_time poly shape).1 (plan_stream shape) reduce
  intro p h C off w
  obtain ⟨tree, n, ord, gen, check⟩ := correct h C off
  refine ⟨tree, orderedLayout ord, ?_, check⟩
  change expandPlan p (compilePlan pre ((p,off),C.code)) = _
  rw [gen, expand_plan]

end Front
