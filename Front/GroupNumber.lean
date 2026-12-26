import Front.PointProgram

namespace Front
open SumsOfProducts

private def pairCode (d : ℕ) : PairWords d ≃ Fin (2^(d+1)) :=
  (childIndex (2^d)).trans (finCongr (pow_succ (2 : ℕ) d).symm)

private theorem pairCode_val {d : ℕ} (j : PairWords d) :
    (pairCode d j).val = copyIndex j.1.val j.2 :=
  childIndex_val j

private theorem pairCode_pivot (d : ℕ) : (pairCode d (pivot d)).val = 0 :=
  (pairCode_val (pivot d)).trans rfl

theorem copyIndex_ne_zero {d : ℕ} (j : PairWords d) :
    copyIndex j.1.val j.2 = 0 ↔ j = pivot d := by
  rw [← pairCode_val j, ← pairCode_pivot d]
  exact Fin.ext_iff.symm.trans (pairCode d).injective.eq_iff

private theorem pairCode_pos {d : ℕ} (j : {j : PairWords d // j ≠ pivot d}) :
    0 < (pairCode d j.val).val := by
  rw [pairCode_val]
  exact Nat.pos_of_ne_zero (fun h => j.property ((copyIndex_ne_zero j.val).mp h))

private def nonpivotOrder (d : ℕ) :
    {j : PairWords d // j ≠ pivot d} ≃ Fin (2^(d+1)-1) :=
  let advance (i : Fin (2^(d+1)-1)) : Fin (2^(d+1)) := ⟨i.val + 1, by omega⟩
  { toFun := fun j => ⟨(pairCode d j.val).val - 1, by
      have pos := pairCode_pos j
      have lt := (pairCode d j.val).isLt
      omega⟩
    invFun := fun i => ⟨(pairCode d).symm (advance i), by
      intro eq
      have h := congrArg (fun j => (pairCode d j).val) eq
      change (pairCode d ((pairCode d).symm (advance i))).val = (pairCode d (pivot d)).val at h
      rw [Equiv.apply_symm_apply, pairCode_pivot] at h
      exact Nat.succ_ne_zero i.val h⟩
    left_inv := by
      intro j
      apply Subtype.ext
      apply (pairCode d).injective
      apply Fin.ext
      simp only [Equiv.apply_symm_apply, advance]
      exact Nat.sub_add_cancel (pairCode_pos j)
    right_inv := by
      intro i
      apply Fin.ext
      simp only [Equiv.apply_symm_apply, advance, Nat.add_sub_cancel] }

private def groupCell (d a : ℕ) :=
  blockOrder (nonpivotOrder d) (Equiv.refl (Prefix a))

private def groupBits (d a : ℕ) :
    GroupIndex d a ≃ (Fin ((2^(d+1)-1)*prefixWidth a) → 𝔽₂) where
  toFun g i := g ((groupCell d a).symm i).1 ((groupCell d a).symm i).2
  invFun z j k := z (groupCell d a (j,k))
  left_inv g := by
    funext j k
    simp only [Equiv.symm_apply_apply]
  right_inv z := by
    funext i
    exact congrArg z ((groupCell d a).apply_symm_apply i)

def groupOrder (d a : ℕ) :
    GroupIndex d a ≃ Fin (2 ^ ((2^(d+1)-1)*prefixWidth a)) :=
  let n := (2^(d+1)-1)*prefixWidth a
  let read (m : Fin (2^n)) (i : Fin n) : 𝔽₂ := if m.val.testBit i.val then 1 else 0
  have recover (z : Fin n → 𝔽₂) : read (bitNumber z) = z := by
    funext i
    simp only [read, bitNumber_testBit]
    rcases bit_cases (z i) with h | h <;> simp [h]
  (groupBits d a).trans
    { toFun := bitNumber
      invFun := read
      left_inv := recover
      right_inv := by
        intro m
        obtain ⟨z, rfl⟩ := (bitNumber_bijective n).2 m
        exact congrArg bitNumber (recover z) }

theorem groupOrder_test {d a : ℕ} (g : GroupIndex d a) (j : PairWords d)
    (ne : j ≠ pivot d) (k : Prefix a) :
    (groupOrder d a g).val.testBit ((copyIndex j.1.val j.2 - 1)*prefixWidth a + k.val) =
      decide (g ⟨j,ne⟩ k = 1) := by
  let x : {j : PairWords d // j ≠ pivot d} := ⟨j,ne⟩
  have pos : (groupCell d a (x,k)).val = (copyIndex j.1.val j.2 - 1)*prefixWidth a + k.val := by
    rw [groupCell, blockOrder_index]
    change ((pairCode d j).val - 1)*prefixWidth a + k.val = _
    rw [pairCode_val]
  rw [← pos]
  change (bitNumber (groupBits d a g)).val.testBit (groupCell d a (x,k)).val = _
  rw [bitNumber_testBit]
  have read : groupBits d a g (groupCell d a (x,k)) = g x k := by
    change g ((groupCell d a).symm (groupCell d a (x,k))).1
      ((groupCell d a).symm (groupCell d a (x,k))).2 = _
    rw [Equiv.symm_apply_apply]
  rw [read]

end Front
