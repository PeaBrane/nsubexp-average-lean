import Front.HiddenProgram

namespace Front

private def childBool : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def childIndex (l : ℕ) : Suffix l ≃ Fin (l*2) :=
  blockOrder (Equiv.refl (Fin l)) childBool

theorem childIndex_val {l : ℕ} (x : Suffix l) :
    (childIndex l x).val = copyIndex x.1.val x.2 := by
  obtain ⟨i, b⟩ := x
  rw [childIndex, blockOrder_index]
  cases b <;> rfl

theorem childIndex_shift {l : ℕ} (x : Suffix l) :
    (childIndex l x).val >>> 1 = x.1.val := by
  rw [childIndex_val, Nat.shiftRight_eq_div_pow, pow_one, copyIndex]
  split <;> omega

theorem childIndex_test {l : ℕ} (x : Suffix l) :
    (childIndex l x).val.testBit 0 = x.2 := by
  obtain ⟨i, b⟩ := x
  have low : copyIndex i.val b % 2 = (if b then 1 else 0) := by
    unfold copyIndex
    split <;> omega
  rw [childIndex_val, Nat.testBit_zero, low]
  cases b <;> rfl

theorem serial_coords {X : Type} {n : ℕ} (c : X ≃ Fin n) :
    (serial c id).map (fun x => (c x).val) = List.range n := by
  refine List.ext_getElem (by simp [serial_length]) fun i hi hj => ?_
  simp only [serial, List.getElem_map, List.getElem_ofFn, id_eq, Equiv.apply_symm_apply,
    List.getElem_range]

theorem taggedViews_serial {A : Type} {t : ℕ} (p : A ≃ Fin t) (v : A → SubsetLabel) :
    taggedViews (serial p v) = serial p (fun a => ((p a).val, v a)) := by
  rw [taggedViews, serial_length]
  unfold serial
  apply ofFn_map_range
  intro i
  change (i.val, (List.ofFn fun j => v (p.symm j)).getD i.val []) =
    ((p (p.symm i)).val, v (p.symm i))
  have hi : i.val < (List.ofFn fun j => v (p.symm j)).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [← List.getElem_eq_getD (h := hi) [], List.getElem_ofFn, Equiv.apply_symm_apply]

end Front
