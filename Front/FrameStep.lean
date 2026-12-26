import Front.FrameRows

namespace Front

variable {R : Type} [CommRing R] (left right : ℕ) (l : RowLayer) (v : ℕ → R)

private theorem frameStep_of_get {gs : List LaneGate} {i : ℕ} {a : LaneGate}
    (h : gs[i]? = some a) : gateStep v gs i = ringOp a.1 (v a.2.1) (v a.2.2) := by
  by_cases hi : i < gs.length
  · rw [List.getElem?_eq_getElem hi] at h
    rw [gateStep, dite_eq_left hi, Option.some.inj h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
    cases h

theorem frameStep_left (i : ℕ) (hi : i < left) :
    gateStep v (frameLayer left right l).2 i = v i := by
  have h : (frameLayer left right l).2[i]? = some (copyAt i) := by
    have bound : i < ((List.range left).map copyAt ++ l.2.map (moveGate left)).length := by
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    have first : i < ((List.range left).map copyAt).length := by simpa using hi
    simp only [frameLayer]
    rw [List.getElem?_append_left bound, List.getElem?_append_left first]
    simp [hi]
  exact frameStep_of_get v h

theorem frameStep_right (i : ℕ) (hi : i < right) :
    gateStep v (frameLayer left right l).2 (left + l.2.length + i) = v (left + l.1 + i) := by
  have h : (frameLayer left right l).2[left + l.2.length + i]? =
      some (copyAt (left + l.1 + i)) := by
    have bound : ((List.range left).map copyAt ++ l.2.map (moveGate left)).length ≤
        left + l.2.length + i := by
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    simp only [frameLayer]
    rw [List.getElem?_append_right bound]
    simp [hi]
  exact frameStep_of_get v h

theorem frameStep_mid (i : ℕ) (hi : i < l.2.length) :
    gateStep v (frameLayer left right l).2 (left + i) =
      gateStep (fun j ↦ v (left + j)) l.2 i := by
  have h : (frameLayer left right l).2[left + i]? = some (moveGate left l.2[i]) := by
    have bound : left + i < ((List.range left).map copyAt ++ l.2.map (moveGate left)).length := by
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    have start : ((List.range left).map copyAt).length ≤ left + i := by
      simp only [List.length_map, List.length_range]
      omega
    simp only [frameLayer]
    rw [List.getElem?_append_left bound, List.getElem?_append_right start]
    simp [List.getElem?_map, List.getElem?_eq_getElem hi]
  rw [frameStep_of_get v h, gateStep, dite_eq_left hi]
  rfl

end Front
