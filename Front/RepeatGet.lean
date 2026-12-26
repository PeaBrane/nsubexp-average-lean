import Front.GateShape
import Front.RepeatSize

namespace Front

/-- Output positions use the output width, while gate addresses use the input width. -/
theorem repeatLayer_get (l : RowLayer) {rows : ℕ} (r : Fin rows) (i : ℕ)
    (hi : i < l.2.length) :
    (repeatLayer rows l)[r.val * l.2.length + i]? = some (moveGate (r.val * l.1) l.2[i]) := by
  induction rows with
  | zero => exact Fin.elim0 r
  | succ rows ih =>
    have step : repeatLayer (rows + 1) l =
        repeatLayer rows l ++ l.2.map (moveGate (rows * l.1)) := by
      simp [repeatLayer, List.range_succ, List.flatMap_append]
    rw [step]
    by_cases hr : r.val < rows
    · have bound : r.val * l.2.length + i < (repeatLayer rows l).length := by
        rw [repeatLayer_length]
        have h := Nat.mul_le_mul_right l.2.length (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at h
        omega
      rw [List.getElem?_append_left bound]
      exact ih ⟨r.val, hr⟩
    · have last : r.val = rows := by omega
      have bound : (repeatLayer rows l).length ≤ rows * l.2.length + i := by
        rw [repeatLayer_length]
        exact Nat.le_add_right _ _
      rw [last, List.getElem?_append_right bound, repeatLayer_length, Nat.add_sub_cancel_left]
      simp [List.getElem?_map, List.getElem?_eq_getElem hi]

end Front
