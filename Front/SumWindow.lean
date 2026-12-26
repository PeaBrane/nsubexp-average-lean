import Front.SumRegisters

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

private theorem sum_next (b n d : ℕ) (xs : List ℕ) :
    sumRegs b n (d + 1) xs = sumStep (sumRegs b n d xs) (2 ^ d) := by
  simp [sumRegs, strides, List.range_succ, List.foldl_append]

private theorem register_count (b n d : ℕ) (xs : List ℕ) :
    (sumRegs b n d xs).length = n := by
  induction d with
  | zero => simp [sumRegs, strides, makeRegisters]
  | succ d ih => rw [sum_next, sumStep, List.length_map, ih]

private theorem register_out (b n d : ℕ) (xs : List ℕ) (j : ℕ) (hj : n ≤ j) :
    (sumRegs b n d xs).getD j emptyReg = emptyReg := by
  have h : (sumRegs b n d xs).length ≤ j := by rw [register_count]; exact hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem register_init (b n : ℕ) (xs : List ℕ) (j : ℕ) (hj : j < n) :
    (sumRegs b n 0 xs).getD j emptyReg = (j, b, residueWord b (xs.getD j 0)) := by
  have h : j < (makeRegisters b n xs).length := by simpa [makeRegisters] using hj
  have init : sumRegs b n 0 xs = makeRegisters b n xs := by simp [sumRegs, strides]
  rw [init, ← List.getElem_eq_getD (h := h) emptyReg]
  simp only [makeRegisters, List.getElem_map, List.getElem_range]

private theorem register_step {ys : List SumReg} {j : ℕ} (hj : j < ys.length) (s : ℕ) :
    (sumStep ys s).getD j emptyReg =
      addReg (ys.getD j emptyReg) (ys.getD ((ys.getD j emptyReg).1 + s) emptyReg) := by
  rw [sumStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  change addReg ys[j] (ys.getD (ys[j].1 + s) emptyReg) = _
  rw [List.getElem_eq_getD (h := hj) emptyReg]

private theorem register_valid (b n d : ℕ) (xs : List ℕ) (j : ℕ) (hj : j < n) :
    ((sumRegs b n d xs).getD j emptyReg).1 = j ∧
    ((sumRegs b n d xs).getD j emptyReg).2.1 = b ∧
    (encNat ((sumRegs b n d xs).getD j emptyReg).2.2).length = b + 1 := by
  induction d with
  | zero =>
    rw [register_init b n xs j hj]
    exact ⟨rfl, rfl, residueWord_size _ _⟩
  | succ d ih =>
    have h : j < (sumRegs b n d xs).length := by rw [register_count]; exact hj
    rw [sum_next, register_step h]
    exact ⟨ih.1, ih.2.1, (updateWord_size _ _ _ _).trans ih.2.2⟩

private theorem register_add (b n d : ℕ) (xs : List ℕ) (j : ℕ) :
    (↑(((sumRegs b n (d + 1) xs).getD j emptyReg).2.2) : ZMod (2 ^ b)) =
      (↑(((sumRegs b n d xs).getD j emptyReg).2.2) : ZMod (2 ^ b)) +
      (↑(((sumRegs b n d xs).getD (j + 2 ^ d) emptyReg).2.2) : ZMod (2 ^ b)) := by
  by_cases hj : j < n
  · have h : j < (sumRegs b n d xs).length := by rw [register_count]; exact hj
    obtain ⟨key, bits, width⟩ := register_valid b n d xs j hj
    rw [sum_next, register_step h]
    simp only [addReg, key, bits]
    exact updateWord_cast (false, true) _ width
  · rw [register_out b n (d + 1) xs j (by omega), register_out b n d xs j (by omega),
      register_out b n d xs (j + 2 ^ d) ((Nat.le_of_not_gt hj).trans (Nat.le_add_right _ _))]
    simp [emptyReg]

/-- Each register sums a window of consecutive inputs, extended by zero beyond the register array. -/
theorem sumRegs_window (b n d : ℕ) (xs : List ℕ) (j : ℕ) :
    (↑(((sumRegs b n d xs).getD j emptyReg).2.2) : ZMod (2 ^ b)) =
      ∑ i ∈ Finset.range (2 ^ d), if j + i < n then (xs.getD (j + i) 0 : ZMod (2 ^ b)) else 0 := by
  induction d generalizing j with
  | zero =>
    by_cases hj : j < n
    · rw [register_init b n xs j hj]
      simp [hj, residueWord_cast]
    · rw [register_out b n 0 xs j (by omega)]
      simp [hj, emptyReg]
  | succ d ih =>
    rw [register_add, ih j, ih (j + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_assoc]

end Front
