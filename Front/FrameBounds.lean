import Front.FrameRows

namespace Front

private theorem frameLayer_valid (left right : ℕ) (l : RowLayer)
    (valid : ∀ a ∈ l.2, a.2.1 < l.1 ∧ a.2.2 < l.1) :
    ∀ a ∈ (frameLayer left right l).2,
      a.2.1 < left + l.1 + right ∧ a.2.2 < left + l.1 + right := by
  intro a ha
  simp only [frameLayer, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with (⟨i, hi, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨j, hj, rfl⟩
  · have h : i < left + l.1 + right := by omega
    exact ⟨h, h⟩
  · have bound {i : ℕ} (hi : i < l.1) : left + i < left + l.1 + right := by omega
    exact ⟨bound (valid g hg).1, bound (valid g hg).2⟩
  · have h := Nat.add_lt_add_left hj (left + l.1)
    exact ⟨h, h⟩

variable {n m : ℕ} {cs : RowCode}

theorem Wired.frame (w : Wired n cs m) (left right : ℕ) :
    Wired (left+n+right) (frameRows left right cs) (left+m+right) := by
  induction w with
  | nil n => exact Wired.nil (left+n+right)
  | @cons n m gs cs valid tail ih =>
    refine Wired.cons (gs := (frameLayer left right (n, gs)).2)
      (frameLayer_valid left right (n, gs) valid) ?_
    rw [frameLayer_length]
    exact ih

theorem RowWidth.frame {k : ℕ} (w : RowWidth k cs) (left right : ℕ) :
    RowWidth (left+k+right) (frameRows left right cs) := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  obtain ⟨nin, nout, valid⟩ := w p hp
  have bound {i : ℕ} (hi : i ≤ k) : left + i + right ≤ left + k + right :=
    Nat.add_le_add (Nat.add_le_add le_rfl hi) le_rfl
  exact ⟨bound nin, (frameLayer_length left right p).le.trans (bound nout),
    frameLayer_valid left right p valid⟩

theorem RowWidth.mono {k j : ℕ} (w : RowWidth k cs) (h : k ≤ j) : RowWidth j cs := by
  intro l hl
  obtain ⟨nin, nout, valid⟩ := w l hl
  exact ⟨nin.trans h, nout.trans h, valid⟩

end Front
