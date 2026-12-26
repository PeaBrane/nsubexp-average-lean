import Front.Stride

namespace Front

private theorem indexed_get (ys : List SignedBit) (j : ℕ) (hj : j < ys.length) :
    (indexCells ys).getD j noCell = (j, ys.getD j (false, false)) := by
  have h : j < (indexCells ys).length := by simpa [indexCells] using hj
  rw [← List.getElem_eq_getD (h := h) noCell]
  simp only [indexCells, List.getElem_map, List.getElem_range]

private theorem step_get {xs : List SignedCell} {n j : ℕ} (s : ℕ)
    (index : xs.map Prod.fst = List.range n) (hj : j < n) :
    ((prodStep xs s).getD j noCell).2 =
      signedMul (xs.getD j noCell).2 (xs.getD (j + s) noCell).2 := by
  have len : xs.length = n := by simpa using congrArg List.length index
  have valid : j < xs.length := by omega
  have key : xs[j].1 = j := by
    have hr : j < (List.range n).length := by simpa using hj
    have eq : (xs.map Prod.fst)[j]? = (List.range n)[j]? := by rw [index]
    rw [List.getElem?_map, List.getElem?_eq_getElem valid, List.getElem?_eq_getElem hr,
      List.getElem_range] at eq
    exact Option.some.inj eq
  rw [prodStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem valid]
  change signedMul xs[j].2 (xs.getD (xs[j].1 + s) noCell).2 = _
  rw [key, List.getElem_eq_getD (h := valid) noCell]

private theorem multiply_next (d F : ℕ) (xs : List SignedCell) :
    multiplyCells (d + 1) F xs = prodStep (multiplyCells d F xs) (2 ^ d * F) := by
  simp [multiplyCells, strides, List.range_succ, List.foldl_append]

/-- Every complete window carries the product of its entries at the prescribed spacing. -/
theorem multiplyCells_value {R : Type} [CommRing R] (d F : ℕ) (ys : List SignedBit) (j : ℕ)
    (room : ∀ i < 2 ^ d, j + i * F < ys.length) :
    (signedInt (((multiplyCells d F (indexCells ys)).getD j noCell).2) : R) =
      ∏ i ∈ Finset.range (2 ^ d), (signedInt (ys.getD (j + i * F) (false, false)) : R) := by
  induction d generalizing j with
  | zero =>
    have hj : j < ys.length := by simpa using room 0 (by decide)
    have init : multiplyCells 0 F (indexCells ys) = indexCells ys := by
      simp [multiplyCells, strides]
    rw [init, indexed_get ys j hj]
    simp
  | succ d ih =>
    have size : (2 : ℕ) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
    rw [size] at room
    have left : ∀ i < 2 ^ d, j + i * F < ys.length := fun i hi ↦ room i (by omega)
    have right : ∀ i < 2 ^ d, j + 2 ^ d * F + i * F < ys.length := by
      intro i hi
      rw [add_assoc, ← add_mul]
      exact room (2 ^ d + i) (by omega)
    have hj : j < ys.length := by simpa using left 0 (by positivity)
    have index : (multiplyCells d F (indexCells ys)).map Prod.fst = List.range ys.length := by
      rw [multiplyCells, prodSteps_fst]
      simp [indexCells, Function.comp_def]
    rw [multiply_next, step_get _ index hj, signedMul_eq, Int.cast_mul, ih j left,
      ih (j + 2 ^ d * F) right, size, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_mul, add_assoc]

end Front
