import Front.PointLabel
import Front.GroupNumber

namespace Front
open SumsOfProducts

variable {I X J : Type} {n a d l : ℕ} {r : Routing I X J d a l}
    (i : I ≃ Fin (2^(d+1))) (c : X ≃ Fin n) (p : ↥r.sels ≃ Fin (2^prefixWidth a))

def decodeArgs (g : GroupIndex d a) (s : ↥r.sels) (x : Routing.ChildPoints d l) : DecodeInput :=
  ((prefixWidth a,l), (groupOrder d a g).val,
    pointLabel (Equiv.refl _) (childIndex l) x,
    (p s).val, viewLabel Fin.val (List.finRange l) (r.orient s.val))

theorem decode_label
    (pair : r.pair = pairAt i)
    (left : ∀ j, (c (r.cut.symm (.inl j))).val = j.val)
    (right : ∀ j, (c (r.cut.symm (.inr j))).val = prefixWidth a + j.val)
    (numbers : ∀ s, bitNumber (r.labels s) = p s)
    (g : GroupIndex d a) (s : ↥r.sels) (x : Routing.ChildPoints d l) :
    decodedLabel (2^(d+1)) n (decodeArgs (r := r) p g s x) =
      pointLabel i c (r.assemble ((g,s),x)) := by
  apply pointLabel_eq
  intro u w
  obtain ⟨j,rfl⟩ := r.pair.symm.surjective u
  obtain ⟨k,rfl⟩ := r.cut.symm.surjective w
  have num : (i (r.pair.symm j)).val = copyIndex j.1.val j.2 := by
    rw [pair]
    exact pairAt_val i j
  rw [r.assemble_eq]
  simp only [changePoint, Equiv.coe_fn_mk, Equiv.apply_symm_apply, num]
  cases k with
  | inl k =>
    have lt : k.val < prefixWidth a := k.isLt
    simp only [left, decodeArgs, decodedBit, ite_eq_left lt, decodePair, Sum.elim_inl,
      Routing.prefixes, dite_eq_left s.property, groupPrefix, Equiv.coe_fn_mk]
    by_cases eq : j = pivot d
    · rw [ite_eq_left ((copyIndex_ne_zero j).mpr eq), dite_eq_left eq, ← numbers s, bitNumber_testBit]
    · rw [ite_eq_right (mt (copyIndex_ne_zero j).mp eq), dite_eq_right eq]
      exact groupOrder_test g j eq k
  | inr k =>
    have bit : decide (k.val ∈ viewLabel Fin.val (List.finRange l) (r.orient s.val)) =
        r.orient s.val k :=
      Bool.eq_iff_iff.mpr (by
        rw [decide_eq_true_eq]
        exact mem_viewLabel Fin.val (List.finRange l) Fin.val_injective (by simp) _ k)
    have high : copyIndex j.1.val j.2 >>> 1 = j.1.val := by
      rw [← childIndex_val j, childIndex_shift]
    have low : (copyIndex j.1.val j.2).testBit 0 = j.2 := by
      rw [← childIndex_val j, childIndex_test]
    have flip : (j.2 != r.orient s.val k) =
        (if j.2 then !(r.orient s.val k) else r.orient s.val k) := by
      cases j.2 <;> cases r.orient s.val k <;> rfl
    simp only [right, decodeArgs, decodedBit, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ↓reduceIte, Nat.add_sub_cancel_left, bit, high, low, flip, decodePair, Sum.elim_inr]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have mem := pointLabel_mem (Equiv.refl (Fin (2^d))) (childIndex l) x j.1
      (k, if j.2 then !(r.orient s.val k) else r.orient s.val k)
    rw [childIndex_val] at mem
    exact mem.trans ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

end Front
