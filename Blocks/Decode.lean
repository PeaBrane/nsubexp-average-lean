import Blocks.Code

/-! # Decoding finite binary circuit descriptions -/

set_option autoImplicit false

namespace Delay

open Complexity

private def decodedSource {n s : ℕ} : Ref n s → Source (Fin n) s
  | .inl i => .input i
  | .inr (.inl b) => .const b
  | .inr (.inr i) => .gate i

private theorem decodedSource_gate {n s : ℕ} {r : Ref n s} {i : Fin s}
    (h : decodedSource r = .gate i) : r = .inr (.inr i) := by
  rcases r with u | (b | j)
  · simp [decodedSource] at h
  · simp [decodedSource] at h
  · simpa [decodedSource] using h

private def decodedRead {n s : ℕ} (x : Fin n → Bool) (y : Fin s → Bool) :
    Source (Fin n) s → Bool
  | .input i => x i
  | .const b => b
  | .gate i => y i

private theorem decodedRead_ref {n s : ℕ} (x : Fin n → Bool) (y : Fin s → Bool)
    (r : Ref n s) : decodedRead x y (decodedSource r) = readRef x y r := by
  rcases r with u | (b | j) <;> rfl

private theorem decodedRead_gate {n : ℕ} (C : Circuit (Fin n) Unit) (x : Fin n → Bool)
    (j : Fin C.size) :
    C.value x j = (C.gate j).fn (fun a ↦ decodedRead x (C.value x) (C.arg j a)) := by
  rw [Circuit.value]
  apply congrArg (C.gate j).fn
  funext a
  cases C.arg j a <;> rfl

private theorem decodedRead_out {n : ℕ} (C : Circuit (Fin n) Unit) (x : Fin n → Bool)
    (u : Unit) : C.eval x u = decodedRead x (C.value x) (C.out u) := by
  unfold Circuit.eval
  cases C.out u <;> rfl

/-- The gate values of the decoded circuit witness the equations in `codeFits`. -/
theorem decode_circuit {H : Lang} {n S d : ℕ} (h : codeExists H n S d) :
    InSizeDepth .binary (atLength H n) S d := by
  obtain ⟨s, hs, level, op, arg, out, ord, correct⟩ := h
  let C : Circuit (Fin n) Unit := {
    size := s
    gate := fun j ↦ ⟨2, op j⟩
    arg := fun j a ↦ decodedSource (arg j a)
    out := fun _ ↦ decodedSource out
    acyclic := fun j a i hi ↦ (ord j a i (decodedSource_gate hi)).1
  }
  refine ⟨C, ?_, Nat.le_of_lt_succ hs, ⟨level, ?_⟩, ?_⟩
  · intro j
    exact Nat.le_refl 2
  · intro j a i hi
    exact (ord j a i (decodedSource_gate hi)).2
  · funext x u
    have eqs : ∀ j, C.value x j = op j (fun a ↦ readRef x (C.value x) (arg j a)) := by
      intro j
      refine (decodedRead_gate C x j).trans ?_
      apply congrArg (op j)
      funext a
      exact decodedRead_ref x (C.value x) (arg j a)
    have spec := correct x (C.value x) eqs
    rw [decodedRead_out]
    change decodedRead x (C.value x) (decodedSource out) = atLength H n x
    rw [decodedRead_ref]
    cases e : readRef x (C.value x) out <;> simp [e] at spec <;> simp [atLength, spec]

end Delay
