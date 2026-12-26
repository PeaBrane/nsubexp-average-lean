import Front.GateShape

namespace Front

theorem repeatLayer_length (rows : ℕ) (l : RowLayer) :
    (repeatLayer rows l).length = rows * l.2.length := by
  let row (r : ℕ) := l.2.map (moveGate (r * l.1))
  have count (rs : List ℕ) : (rs.flatMap row).length = rs.length * l.2.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      change (row r ++ rs.flatMap row).length = _
      rw [List.length_append, ih, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
      simp only [row, List.length_map]
  simpa only [repeatLayer, row, List.length_range] using count (List.range rows)

theorem RowSize.repeatCode_size {c : RowBuilder} (h : RowSize c) : GateSize (repeatCode c) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, fun p rows ↦ ?_⟩
  obtain ⟨depth, bounds⟩ := hd p
  have base : (p + 2) ^ d ≤ (p + rows + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have budget {n : ℕ} (hn : n ≤ gateLimit d p 0) :
      rows * n ≤ gateLimit (d + 1) p rows := by
    simp only [gateLimit, Nat.add_zero] at hn
    rw [gateLimit, pow_succ (p + rows + 2), ← Nat.mul_assoc, Nat.mul_comm rows n]
    exact Nat.mul_le_mul (hn.trans (Nat.mul_le_mul_left _ base)) (by omega)
  simp only [repeatCode, setupProducts, List.length_map]
  refine ⟨depth.trans (base.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))), ?_⟩
  intro gs hgs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hgs
  obtain ⟨nin, nout, valid⟩ := bounds l hl
  refine ⟨(repeatLayer_length rows l).le.trans (budget nout), ?_⟩
  intro a ha
  unfold repeatLayer at ha
  obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have address (k : ℕ) (hk : k < l.1) : r * l.1 + k ≤ gateLimit (d + 1) p rows := by
    calc
      _ ≤ r * l.1 + l.1 := Nat.add_le_add le_rfl hk.le
      _ = (r + 1) * l.1 := (Nat.succ_mul r l.1).symm
      _ ≤ rows * l.1 := Nat.mul_le_mul_right _ (List.mem_range.mp hr)
      _ ≤ _ := budget nin
  exact ⟨address _ (valid b hb).1, address _ (valid b hb).2⟩

end Front
