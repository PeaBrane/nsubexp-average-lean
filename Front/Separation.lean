import Front.ResultRules
import Front.BranchStepTime
import Front.ExpandTime
import Front.OutputTemplate
import Front.OutputTime

/-! The generator and its proof use the same order of the inputs at every
node. There is no advice about schedules, selectors or circuit layouts. -/

namespace Front
open SumsOfProducts

/-- A single language in every nondeterministic root-exponential time
class outside nonuniform NC¹. -/
theorem nsubexp_not_subset_nc1 :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  obtain ⟨C,bounds⟩ := core_rows_poly
  refine transfer_of_traversal (compilerTraversal_time branchStep branchStep_time)
    (compilationLimit_time C) finishResult_time ?_
  intro p h
  refine ⟨resultGood (coreBits p),outputTermOrder p,compilerTraversal_rules _,
    result_bound h (bounds h),?_,finishResult_eq h⟩
  simp only [compilationLimit,List.length_range]
  exact Nat.le_add_right _ _

end Front
