import Front.VisitRun
import Front.VisitStep
import Front.VisitSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun

namespace Front.Traversal
open Cslib Cslib.Encoding SumsOfProducts Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {A : Type} [Inhabited A] (t : Traversal A) (v : A ↪ List Bool)
    (limit : ℕ × List ℕ → ℕ)

def start (z : ℕ × List ℕ) : Pending A :=
  (pushIfFits encVisit (limit z) ((false,Nat.log 2 z.1 / 64),rootNode z) [],[])

/-- A fixed number of transitions. Both stacks discard oversized pushes. -/
def run (z : ℕ × List ℕ) : A :=
  let count := 2 * (blockCount z.1)^2
  let final := (t.step v z.2 (limit z))^[count] (start limit z)
  final.2.headD default

theorem run_eq (z : ℕ × List ℕ)
    (ok : t.Within v z.2 (limit z) (Nat.log 2 z.1 / 64) (rootNode z)) :
    t.run v limit z = t.eval z.2 (Nat.log 2 z.1 / 64) (rootNode z) := by
  let d := Nat.log 2 z.1 / 64
  have le : steps d ≤ 2 * (blockCount z.1)^2 := steps_bound d
  have idle (a : A) (k : ℕ) : (t.step v z.2 (limit z))^[k] ([],[a]) = ([],[a]) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      rfl
  unfold run
  dsimp only [start]
  rw [pushIfFits, ite_eq_left (within_enter ok), ← Nat.sub_add_cancel le,
    Function.iterate_add_apply, visit_run ok, idle]
  rfl

theorem run_time (ht : t.Timed v) (hl : ComputableInPolyTime limit encWidthSetup encUnary) :
    ComputableInPolyTime (t.run v limit) encWidthSetup v := by
  have width := fst encUnary (encList encNat)
  have count := visitCount_time.comp width
  have param := (snd encUnary (encList encNat)).prod hl
  have c := ((const (encOut := encBool) false).prod (nodeDepth_time.comp width)).prod rootNode_time
  have init : ComputableInPolyTime (start (A := A) limit) encWidthSetup (encPending v) :=
    ((pushIfFits_time encVisit).comp ((hl.prod c).prod (const []))).prod (const (encOut := encList v) [])
  have T := count.polyBounded
  have B := hl.polyBounded
  have bound := polyBounded_encStacks (.add (.mul (.const 4) T) (.const 1)) T B B
  have runAll := iterateWith (step := fun q : List ℕ × ℕ => t.step v q.1 q.2)
    param count init (step_time ht) bound (by
      intro z i hi
      refine (visit_size t v z.2 (limit z) (Nat.log 2 z.1 / 64) (rootNode z) i).trans ?_
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left 4 hi) 1))) (Nat.mul_le_mul_right _ hi)) 1)
  unfold encPending at runAll
  exact listHeadDWithInput runAll.snd' (const default)

end Front.Traversal
