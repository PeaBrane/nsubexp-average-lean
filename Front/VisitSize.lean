import Front.Traversal

namespace Front.Traversal
open Cslib Cslib.Encoding Turing.MultiTapeTM

private def StackFits {B : Type} (v : B ↪ List Bool) (limit n : ℕ) (xs : List B) : Prop :=
  xs.length ≤ n ∧ ∀ x ∈ xs, (v x).length ≤ limit

section
variable {B : Type} {v : B ↪ List Bool} {limit n : ℕ} {xs : List B}

private theorem stack_weaken (ok : StackFits v limit n xs) {m : ℕ} (le : n ≤ m) :
    StackFits v limit m xs :=
  ⟨ok.1.trans le, ok.2⟩

private theorem stack_pop (ok : StackFits v limit n xs) :
    StackFits v limit n xs.tail := by
  cases xs with
  | nil => exact ok
  | cons x xs =>
    exact ⟨(Nat.le_succ xs.length).trans ok.1, fun y hy ↦ ok.2 y (List.mem_cons_of_mem x hy)⟩

private theorem stack_push (ok : StackFits v limit n xs) (x : B) :
    StackFits v limit (n + 1) (pushIfFits v limit x xs) := by
  unfold pushIfFits
  split
  · rename_i fit
    refine ⟨Nat.succ_le_succ ok.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact fit
    · exact ok.2 y mem
  · exact stack_weaken ok (Nat.le_succ _)

end

private theorem enter_fits (ids : List ℕ) (limit d : ℕ) (z : NodeInput)
    {n : ℕ} {cs : List Visit} (ok : StackFits encVisit limit n cs) :
    StackFits encVisit limit (n + 4) (enter ids limit d z cs) := by
  dsimp only [enter]
  exact stack_push (stack_push (stack_push (stack_push ok _) _) _) _

private def PendingFits {A : Type} (v : A ↪ List Bool) (limit i : ℕ) (st : Pending A) : Prop :=
  StackFits encVisit limit (4 * i + 1) st.1 ∧ StackFits v limit i st.2

private theorem step_fits {A : Type} [Inhabited A] (t : Traversal A) (v : A ↪ List Bool)
    (ids : List ℕ) (limit : ℕ) {i : ℕ} {st : Pending A} (ok : PendingFits v limit i st) :
    PendingFits v limit (i + 1) (t.step v ids limit st) := by
  have cmds := stack_weaken ok.1 (show 4 * i + 1 ≤ 4 * (i + 1) + 1 by omega)
  have vals := stack_weaken ok.2 (Nat.le_succ i)
  dsimp only [step]
  split
  · exact ⟨cmds, vals⟩
  · split
    · exact ⟨stack_pop cmds, stack_push (stack_pop (stack_pop (stack_pop ok.2))) _⟩
    · split
      · exact ⟨stack_pop cmds, stack_push ok.2 _⟩
      · exact ⟨stack_weaken (enter_fits ids limit _ _ (stack_pop ok.1)) (by omega), vals⟩

theorem visit_size {A : Type} [Inhabited A] (t : Traversal A) (v : A ↪ List Bool)
    (ids : List ℕ) (limit d : ℕ) (z : NodeInput) (i : ℕ) :
    (encPending v ((t.step v ids limit)^[i]
      (pushIfFits encVisit limit ((false, d), z) [], []))).length ≤
      2 * ((4 * i + 1) * (2 * limit + 1)) + i * (2 * limit + 1) + 1 := by
  let start : Pending A := (pushIfFits encVisit limit ((false, d), z) [], [])
  have ok : PendingFits v limit i ((t.step v ids limit)^[i] start) := by
    induction i with
    | zero =>
      have empty : StackFits encVisit limit 0 [] := by simp [StackFits]
      exact ⟨stack_push empty ((false, d), z), show StackFits v limit 0 [] by simp [StackFits]⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact step_fits t v ids limit ih
  have cmds := (length_encList_le encVisit _ ok.1.2).trans (Nat.mul_le_mul_right _ ok.1.1)
  have vals := (length_encList_le v _ ok.2.2).trans (Nat.mul_le_mul_right _ ok.2.1)
  rw [encPending, Cslib.Encoding.length_encProd, Nat.add_right_comm _ 1]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 cmds) vals) 1

end Front.Traversal
