import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Data.Fintype.EquivFin
import Shared.Complexity.Definitions.TuringMachine

/-! Exact simulation of a deterministic binary Cslib machine in the Shared model. -/

namespace Front

open Turing

variable {k n : ℕ} {Q : Type*} {x y : List Bool}

private def move : SignType → Complexity.Move
  | .neg => .left
  | .zero => .stay
  | .pos => .right

private lemma move_offset (m : SignType) : (move m).offset = (m.cast : ℤ) := by
  cases m <;> rfl

private lemma input_head_eq {l : ℕ} (p : Fin (l + 2)) (m : SignType) :
    min ((p.val : ℤ) + (move m).offset).toNat (l + 1) = (moveInputPos p m).val := by
  rw [move_offset]
  have := val_moveInputPos_eq p m
  omega

private lemma input_eq (c : Cfg k Bool Q x) :
    Complexity.TuringMachine.inputCell x c.inputPos.val = c.inputSymbol := by
  cases h : c.inputPos.val with
  | zero => exact (inputSymbol_eq_none_of_boundary (cfg := c) (.inl h)).symm
  | succ i =>
    change x[i]? = c.inputSymbol
    by_cases hi : i < x.length
    · rw [List.getElem?_eq_getElem hi, inputSymbolInner (cfg := c) i (by omega) hi]
    · have hb : c.inputPos.val = x.length + 1 := by
        have := c.inputPos.isLt
        omega
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hi),
        inputSymbol_eq_none_of_boundary (cfg := c) (.inr hb)]

/-- Number the states by `e`. A skipped write copies the symbol under the head, while
`some none` explicitly writes a blank. -/
noncomputable def sharedMachine (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin n) :
    Complexity.TuringMachine where
  states := n
  tapes := k
  start := e M.q₀
  action q b w :=
    let a := M.tr (e.symm q) b w
    { next := a.state.map e
      inputMove := move a.inputTape
      write := fun i ↦ (a.workTapes i).1.getD (w i)
      move := fun i ↦ move (a.workTapes i).2
      print := a.output }

/-- Reindex the state and forget the proof bounding the input position. -/
noncomputable def sharedCfg (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin n) (c : Cfg k Bool Q x) :
    (sharedMachine M e).Config where
  state := c.state.map e
  inputHead := c.inputPos.val
  tape := c.workTapes
  head := c.workTapePos
  output := c.output

private lemma tape_eq (c : Cfg k Bool Q x) (a : Action k Bool Q) :
    (fun i j ↦ if j = c.workTapePos i then (a.workTapes i).1.getD (c.workTapeSymbols i)
               else c.workTapes i j) = (a.apply c).workTapes := by
  funext i j
  cases hw : (a.workTapes i).1 <;> by_cases hj : j = c.workTapePos i <;>
    simp [Action.apply, Cfg.workTapeSymbols, hw, hj]

private lemma cfg_eq {M : Complexity.TuringMachine} {u v : M.Config}
    (hs : u.state = v.state) (hi : u.inputHead = v.inputHead) (ht : u.tape = v.tape)
    (hh : u.head = v.head) (ho : u.output = v.output) : u = v := by
  cases u
  cases v
  congr 1 <;> assumption

/-- One Cslib step is exactly one Shared step, including after halting. -/
theorem shared_step (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin n) (c : Cfg k Bool Q x) :
    (sharedMachine M e).step x (sharedCfg M e c) = sharedCfg M e (M.step c) := by
  cases h : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt (tm := M) h]
    simp only [Complexity.TuringMachine.step, sharedCfg, h] <;> rfl
  | some q =>
    rw [MultiTapeTM.step_of_state (tm := M) h]
    simp only [Complexity.TuringMachine.step, sharedCfg, sharedMachine, h, Option.map_some,
      input_eq, Equiv.symm_apply_apply]
    let a := M.tr q c.inputSymbol c.workTapeSymbols
    refine cfg_eq rfl (input_head_eq c.inputPos a.inputTape) (tape_eq c a) ?_ rfl
    funext i
    exact congrArg (c.workTapePos i + ·) (move_offset (a.workTapes i).2)

/-- The translated machine agrees at every time, including on nonhalting inputs. -/
theorem shared_run (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin n) (x : List Bool) (t : ℕ) :
    (sharedMachine M e).run x t = sharedCfg M e (M.runFrom (M.initCfg x) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Complexity.TuringMachine.run, ih, shared_step]
    unfold MultiTapeTM.runFrom
    rw [Function.iterate_succ_apply']

/-- The Cslib computation gives the same output by the same deadline. -/
theorem shared_outputs_of_computes {M : MultiTapeTM k Bool Q} (e : Q ≃ Fin n) {t s : ℕ}
    (h : M.ComputesInTimeAndSpace x y t s) : (sharedMachine M e).Outputs x y t := by
  obtain ⟨p, hhead, hh, hout, ht, _⟩ :=
    (MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath (tm := M)).mp h
  have hp : M.runFrom (M.initCfg x) p.length = p.last := by
    rw [← hhead, MultiTapeTM.runPath_last_eq_runFrom (tm := M) p]
  have hhalt : (M.runFrom (M.initCfg x) p.length).state = none := by
    rw [hp]
    exact hh
  have heq := MultiTapeTM.runFrom_eq_of_halt M (M.initCfg x) ht hhalt
  rw [Complexity.TuringMachine.Outputs, shared_run, heq, hp]
  exact ⟨congrArg (Option.map e) (show p.last.state = none from hh), hout⟩

/-- A single Shared machine works on all encoded inputs with the original time bound. -/
theorem shared_outputs {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t s : α → ℕ}
    (h : MultiTapeTM.ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ M : Complexity.TuringMachine, ∀ a, M.Outputs (encIn a) (encOut (f a)) (t a) := by
  obtain ⟨k, Q, hQ, M, hM⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨sharedMachine M e, fun a ↦ shared_outputs_of_computes e (hM a)⟩

end Front
