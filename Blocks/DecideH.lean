import Blocks.Check
import Shared.Complexity.Computability.Rules

namespace Delay

open Complexity

universe u

/-- A computed table of bits can be read out in order, including at length zero. -/
@[computable] theorem ctime_ofFn {α : Type u} {e : α → Tree} {n : α → ℕ}
    {x : ∀ a, Fin (n a) → Bool} (hn : CTime e n) (hx : CTime e x) :
    CTime e fun a ↦ List.ofFn (x a) := by
  let code (a : α) := Complexity.Tree.node (enc (n a)) (enc (x a))
  have h := PTree.self (e := code)
  have hl : PTime code n := h.fst
  have ht : PTime code x := h.snd
  exact (CTree.node hn hx).lift (PTime.ofFn (f := x) hl ht.unlam)

set_option maxHeartbeats 1000000 in
/-- The verifier's clock bounds both the witness length and each simulation. -/
theorem decidable_nexp {H : Lang} (h : H ∈ NEXP) : Complexity.IsDecidable H := by
  classical
  obtain ⟨a, M, c, hM⟩ := h
  let t (x : List Bool) := c * 2 ^ (x.length ^ a) + c
  have hd : CDec enc fun x : List Bool ↦
      ∃ l < t x + 1, ¬∀ w : Fin l → Bool, ¬M.Outputs (encode (x, List.ofFn w)) [true] (t x) := by
    unfold t
    computable
  apply CDec.isDecidable
  refine hd.congr fun x ↦ ?_
  rw [hM x]
  constructor
  · rintro ⟨w, len, out⟩
    refine ⟨w.length, Nat.lt_succ_of_le len, fun hn ↦ hn w.get ?_⟩
    have eq : List.ofFn w.get = w := by
      apply List.ext_getElem
      · exact List.length_ofFn
      intro i _ _
      simp
    rw [eq]
    exact out
  · rintro ⟨l, len, yes⟩
    obtain ⟨w, out⟩ := not_forall.mp yes
    refine ⟨List.ofFn w, ?_, not_not.mp out⟩
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ len

end Delay
