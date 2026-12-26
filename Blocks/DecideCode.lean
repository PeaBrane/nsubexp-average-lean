import Blocks.Code
import Blocks.DecideH
import Shared.Complexity.Computability.Rules

namespace Delay

open Complexity

section

variable {α : Type} {e : α → Tree} {n s d : α → ℕ}

private theorem ctime_readRef {x : ∀ a, Fin (n a) → Bool} {y : ∀ a, Fin (s a) → Bool}
    {r : ∀ a, Ref (n a) (s a)} (hx : CTime e x) (hy : CTime e y) (hr : CTime e r) :
    CTime e (fun a ↦ readRef (x a) (y a) (r a)) := by
  refine CTime.sumElim (f := x) (g := fun a ↦ Sum.elim (fun b : Bool ↦ b) (y a)) hr ?_ ?_
  · computable
  · computable

variable {level : ∀ a, Fin (s a) → Fin (d a)}
  {arg : ∀ a, Fin (s a) → Fin 2 → Ref (n a) (s a)}

set_option maxHeartbeats 800000 in
private theorem cdec_ordered (hs : CTime e s) (hl : CTime e level) (ha : CTime e arg) :
    CDec e (fun a ↦ ordered (level a) (arg a)) := by
  unfold ordered
  computable

set_option maxHeartbeats 1600000 in
private theorem cdec_codeFits {H : Lang} {op : ∀ a, Fin (s a) → Op}
    {out : ∀ a, Ref (n a) (s a)} (h : Complexity.IsDecidable H)
    (hn : CTime e n) (hs : CTime e s) (hl : CTime e level) (ho : CTime e op)
    (ha : CTime e arg) (hout : CTime e out) :
    CDec e (fun a ↦ codeFits H (n a) (s a) (d a) (level a) (op a) (arg a) (out a)) := by
  unfold codeFits
  computable [cdec_ordered, ctime_readRef, ctime_ofFn]

end

set_option maxHeartbeats 2000000 in
/-- The circuit description and all tables quantified over in its check are finite. -/
theorem decide_code {H : Lang} (h : Complexity.IsDecidable H) :
    Complexity.IsDecidable {p : ℕ × ℕ × ℕ | codeExists H p.1 p.2.1 p.2.2} := by
  classical
  refine Complexity.IsDecidable.congr (A := {p : ℕ × ℕ × ℕ |
    ∃ s < p.2.1 + 1, ¬∀ level op arg out, ¬codeFits H p.1 s p.2.2 level op arg out}) ?_ ?_
  · computable [cdec_codeFits]
  · intro p
    simp only [Set.mem_setOf_eq, codeExists, not_forall, not_not]

end Delay
