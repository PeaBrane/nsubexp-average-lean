import Front.RepeatRows

namespace Front

private theorem repeatLayer_valid (rows : ℕ) (l : RowLayer)
    (valid : ∀ a ∈ l.2, a.2.1 < l.1 ∧ a.2.2 < l.1) :
    ∀ a ∈ repeatLayer rows l, a.2.1 < rows * l.1 ∧ a.2.2 < rows * l.1 := by
  intro a ha
  unfold repeatLayer at ha
  obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have address {j : ℕ} (hj : j < l.1) : r * l.1 + j < rows * l.1 := by
    refine (Nat.add_lt_add_left hj (r * l.1)).trans_le ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.mem_range.mp hr)
  exact ⟨address (valid b hb).1, address (valid b hb).2⟩

variable {n m : ℕ} {cs : RowCode}

theorem Wired.repeated (w : Wired n cs m) (rows : ℕ) :
    Wired (rows*n) (repeatRows rows cs) (rows*m) := by
  induction w with
  | nil n => exact Wired.nil (rows*n)
  | @cons n m gs cs valid tail ih =>
    refine Wired.cons (repeatLayer_valid rows (n, gs) valid) ?_
    rw [repeatLayer_length]
    exact ih

theorem RowWidth.repeated {k : ℕ} (w : RowWidth k cs) (rows : ℕ) :
    RowWidth (rows*k) (repeatRows rows cs) := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  obtain ⟨nin, nout, valid⟩ := w p hp
  exact ⟨Nat.mul_le_mul_left rows nin,
    (repeatLayer_length rows p).le.trans (Nat.mul_le_mul_left rows nout),
    repeatLayer_valid rows p valid⟩

theorem Wired.repeated_eval (w : Wired n cs m) {R : Type} [CommRing R] {rows : ℕ}
    (r : Fin rows) (z : ℕ → R) (i : Fin m) :
    evalRow (repeatRows rows cs) z (r.val*m+i.val) =
      evalRow cs (fun j => z (r.val*n+j)) i.val := by
  unfold evalRow repeatRows
  rw [List.map_map]
  exact w.repeat_eval r z (fun j => z (r.val*n+j)) (fun _ _ => rfl) i.val i.isLt

end Front
