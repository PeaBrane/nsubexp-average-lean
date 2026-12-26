import Blocks.Code

set_option autoImplicit false

namespace Delay

open Complexity

private def encodeRef {n s : ℕ} : Source (Fin n) s → Ref n s
  | .input i => .inl i
  | .const b => .inr (.inl b)
  | .gate j => .inr (.inr j)

private theorem encodeRef_gate {n s : ℕ} {w : Source (Fin n) s} {i : Fin s}
    (h : encodeRef w = .inr (.inr i)) : w = .gate i := by
  cases w with
  | input _ => simp [encodeRef] at h
  | const _ => simp [encodeRef] at h
  | gate j => simpa [encodeRef] using h

private theorem encoded_gate_value {n : ℕ} (C : Circuit (Fin n) Unit) (x : Fin n → Bool)
    (j : Fin C.size) :
    readRef x (C.value x) (encodeRef (.gate j)) =
      (C.gate j).fn (fun a ↦ readRef x (C.value x) (encodeRef (C.arg j a))) := by
  change C.value x j = _
  rw [Circuit.value]
  apply congrArg (C.gate j).fn
  funext a
  cases C.arg j a <;> rfl

/-- Pad missing arguments with false and let the operation ignore those positions. -/
theorem encode_circuit {H : Lang} {n S d : ℕ}
    (h : InSizeDepth .binary (atLength H n) S d) : codeExists H n S d := by
  obtain ⟨C, gates, size, ⟨level, lower⟩, computes⟩ := h
  let slot (j : Fin C.size) (a : Fin (C.gate j).arity) : Fin 2 :=
    ⟨a.val, Nat.lt_of_lt_of_le a.isLt (gates j)⟩
  let op : Fin C.size → Op := fun j v ↦ (C.gate j).fn (fun a ↦ v (slot j a))
  let arg : Fin C.size → Fin 2 → Ref n C.size := fun j a ↦
    if ha : a.val < (C.gate j).arity then encodeRef (C.arg j ⟨a.val, ha⟩)
    else .inr (.inl false)
  have original (j : Fin C.size) (a : Fin (C.gate j).arity) :
      arg j (slot j a) = encodeRef (C.arg j a) := by
    simp only [arg, slot, dif_pos a.isLt]
  refine ⟨C.size, Nat.lt_succ_of_le size, level, op, arg, encodeRef (C.out ()), ?_, ?_⟩
  · intro j a i hi
    by_cases ha : a.val < (C.gate j).arity
    · have he : encodeRef (C.arg j ⟨a.val, ha⟩) = .inr (.inr i) := by
        simpa only [arg, dif_pos ha] using hi
      have hi' := encodeRef_gate he
      exact ⟨C.acyclic j _ i hi', lower j _ i hi'⟩
    · simp [arg, ha] at hi
  intro x y hy
  have wire (k : ℕ) (w : Source (Fin n) C.size) (below : ∀ j, w = .gate j → j.val < k) :
      readRef x y (encodeRef w) = readRef x (C.value x) (encodeRef w) := by
    induction k using Nat.strong_induction_on generalizing w with
    | _ k ih =>
      cases w with
      | input _ => rfl
      | const _ => rfl
      | gate j =>
        refine (hy j).trans ?_
        refine Eq.trans ?_ (encoded_gate_value C x j).symm
        change (C.gate j).fn (fun a ↦ readRef x y (arg j (slot j a))) = _
        apply congrArg (C.gate j).fn
        funext a
        rw [original]
        exact ih j.val (below j rfl) (C.arg j a) (fun i hi ↦ C.acyclic j a i hi)
  have output : readRef x (C.value x) (encodeRef (C.out ())) = C.eval x () := by
    unfold Circuit.eval
    cases C.out () <;> rfl
  rw [wire C.size (C.out ()) (fun j _ ↦ j.isLt), output, computes]
  simp [atLength]

end Delay
