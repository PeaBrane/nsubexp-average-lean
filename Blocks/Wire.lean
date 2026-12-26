import Shared.Complexity.Definitions.CircuitClasses

/-! # Fixing a suffix of the input to a Boolean circuit -/

set_option autoImplicit false

namespace Delay

open Complexity

private def pinSource {n s : ℕ} (m : ℕ) (b : Fin n → Bool) :
    Source (Fin n) s → Source (Fin m) s
  | .input i => if hi : i.val < m then .input ⟨i.val, hi⟩ else .const (b i)
  | .const c => .const c
  | .gate j => .gate j

private theorem pinSource_gate {m n s : ℕ} {b : Fin n → Bool} {w : Source (Fin n) s}
    {i : Fin s} (h : pinSource m b w = .gate i) : w = .gate i := by
  cases w with
  | input j => by_cases hj : j.val < m <;> simp [pinSource, hj] at h
  | const c => simp [pinSource] at h
  | gate j => simpa [pinSource] using h

private def pinCircuit {n : ℕ} (m : ℕ) (b : Fin n → Bool) (C : Circuit (Fin n) Unit) :
    Circuit (Fin m) Unit where
  size := C.size
  gate := C.gate
  arg j a := pinSource m b (C.arg j a)
  out u := pinSource m b (C.out u)
  acyclic j a i h := C.acyclic j a i (pinSource_gate (m := m) (b := b) h)

private def wireValue {ι : Type} (C : Circuit ι Unit) (x : ι → Bool) (w : Source ι C.size) :
    Bool :=
  match w with
  | .input i => x i
  | .const c => c
  | .gate j => C.value x j

private theorem wireValue_gate {ι : Type} (C : Circuit ι Unit) (x : ι → Bool) (j : Fin C.size) :
    wireValue C x (.gate j) = (C.gate j).fn (fun a ↦ wireValue C x (C.arg j a)) := by
  change C.value x j = _
  rw [Circuit.value]
  apply congrArg (C.gate j).fn
  funext a
  cases C.arg j a <;> rfl

private theorem wireValue_out {ι : Type} (C : Circuit ι Unit) (x : ι → Bool) (u : Unit) :
    C.eval x u = wireValue C x (C.out u) := by
  unfold Circuit.eval
  cases C.out u <;> rfl

private theorem pinCircuit_wire {m n : ℕ} (C : Circuit (Fin n) Unit) (b : Fin n → Bool)
    (x : Fin m → Bool) (k : ℕ) (w : Source (Fin n) C.size)
    (below : ∀ j, w = .gate j → j.val < k) :
    wireValue (pinCircuit m b C) x (pinSource m b w) =
      wireValue C (fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else b i) w := by
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    cases w with
    | input i => by_cases hi : i.val < m <;> simp [pinSource, hi, wireValue]
    | const c => rfl
    | gate j =>
      change wireValue (pinCircuit m b C) x (.gate j) = _
      refine (wireValue_gate (pinCircuit m b C) x j).trans ?_
      refine Eq.trans ?_ (wireValue_gate C
        (fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else b i) j).symm
      refine congrArg (C.gate j).fn ?_
      funext a
      exact ih j.val (below j rfl) (C.arg j a) (fun i hi ↦ C.acyclic j a i hi)

/-- Hardwiring suffix inputs to constants preserves the gate count and depth bound. -/
theorem fix_suffix {m n s d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : Complexity.InSizeDepth .binary f s d) (le : m ≤ n) (b : Fin n → Bool) :
    Complexity.InSizeDepth .binary
      (fun x : Fin m → Bool ↦ f (fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else b i)) s d := by
  clear le
  obtain ⟨C, gates, size, ⟨level, lower⟩, computes⟩ := h
  refine ⟨pinCircuit m b C, gates, size, ⟨level, ?_⟩, ?_⟩
  · intro j a i hi
    exact lower j a i (pinSource_gate (m := m) (b := b) hi)
  · funext x u
    let y : Fin n → Bool := fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else b i
    change (pinCircuit m b C).eval x u = f y
    have hy : C.eval y u = f y := by rw [computes]
    rw [← hy, wireValue_out, wireValue_out]
    exact pinCircuit_wire C b x C.size (C.out u) (fun j _ ↦ j.isLt)

end Delay
