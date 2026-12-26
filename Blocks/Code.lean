import Blocks.Guard

namespace Delay

open Complexity

abbrev Ref (n s : ℕ) := (Fin n) ⊕ Bool ⊕ (Fin s)
abbrev Op := (Fin 2 → Bool) → Bool

def readRef {n s : ℕ} (x : Fin n → Bool) (y : Fin s → Bool) : Ref n s → Bool :=
  Sum.elim x (Sum.elim id y)

def ordered {n s d : ℕ} (level : Fin s → Fin d) (arg : Fin s → Fin 2 → Ref n s) : Prop :=
  ∀ j a i, arg j a = Sum.inr (Sum.inr i) → i < j ∧ level i < level j

def codeFits (H : Lang) (n s d : ℕ) (level : Fin s → Fin d)
    (op : Fin s → Op) (arg : Fin s → Fin 2 → Ref n s) (out : Ref n s) : Prop :=
  ordered level arg ∧
  ∀ (x : Fin n → Bool) (y : Fin s → Bool),
    (∀ j, y j = op j (fun a ↦ readRef x y (arg j a))) →
    (readRef x y out = true ↔ List.ofFn x ∈ H)

def codeExists (H : Lang) (n S d : ℕ) : Prop :=
  ∃ s < S + 1, ∃ level op arg out, codeFits H n s d level op arg out

end Delay
