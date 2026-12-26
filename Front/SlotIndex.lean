import Front.MaskProgram

namespace Front

private def slotBit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def slotIndex (a : ℕ) : Slots a ≃ Fin (prefixWidth a + 1) :=
  (blockOrder (Equiv.refl (Fin (64 * (a+1)))) slotBit).trans
    (finCongr (by unfold prefixWidth; omega))

theorem slotIndex_val {a : ℕ} (s : Slots a) :
    (slotIndex a s).val = copyIndex s.1.val s.2 := by
  obtain ⟨i, b⟩ := s
  change (blockOrder (Equiv.refl _) slotBit (i, b)).val = copyIndex i.val b
  rw [blockOrder_index]
  cases b <;> rfl

theorem slotIndex_order (a : ℕ) :
    (serial (slotIndex a) id).map (fun s => (slotIndex a s).val) =
      List.range (prefixWidth a + 1) := by
  refine List.ext_getElem (by simp [serial_length]) fun i hi hj => ?_
  simp only [serial, List.getElem_map, List.getElem_ofFn, id_eq, Equiv.apply_symm_apply,
    List.getElem_range]

end Front
