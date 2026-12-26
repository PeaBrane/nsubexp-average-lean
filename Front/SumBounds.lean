import Front.SumRegisters

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

private theorem addReg_width (x y : SumReg) :
    (encSumReg (addReg x y)).length = (encSumReg x).length := by
  rcases x with ⟨i, b, v⟩
  simp only [addReg, encSumReg, Cslib.Encoding.length_encProd, updateWord_size]

private theorem sumSteps_widths (is : List ℕ) (xs : List SumReg) :
    (is.foldl sumStep xs).map (fun x ↦ (encSumReg x).length) =
      xs.map (fun x ↦ (encSumReg x).length) := by
  induction is generalizing xs with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons, ih]
    simp only [sumStep, List.map_map, Function.comp_def, addReg_width]

theorem sumSteps_length (is : List ℕ) (xs : List SumReg) :
    (is.foldl sumStep xs).length = xs.length := by
  simpa using congrArg List.length (sumSteps_widths is xs)

theorem sumSteps_cellMax (is : List ℕ) (xs : List SumReg) :
    listMax (fun x ↦ (encSumReg x).length) (is.foldl sumStep xs) ≤
      listMax (fun x ↦ (encSumReg x).length) xs := by
  apply listMax_le
  intro x hx
  have hw : (encSumReg x).length ∈ xs.map (fun y ↦ (encSumReg y).length) := by
    rw [← sumSteps_widths is xs]
    exact List.mem_map_of_mem (f := fun y ↦ (encSumReg y).length) hx
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp hw
  exact eq.symm.le.trans (le_listMax (f := fun z ↦ (encSumReg z).length) hy)

theorem sumSteps_size (is : List ℕ) (xs : List SumReg) :
    (encList encSumReg (is.foldl sumStep xs)).length = (encList encSumReg xs).length := by
  simp only [Cslib.Encoding.length_encList, List.map_map, Function.comp_def,
    sumSteps_widths, sumSteps_length]

theorem makeRegisters_width (b n : ℕ) (xs : List ℕ) :
    listMax (fun x ↦ (encSumReg x).length) (makeRegisters b n xs) ≤
      2 * (encNat n).length + 1 + (2 * b + 1 + (b + 1)) := by
  apply listMax_le
  intro x hx
  unfold makeRegisters at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hin := length_encNat_mono (List.mem_range.mp hi).le
  simp only [encSumReg, Cslib.Encoding.length_encProd, Turing.MultiTapeTM.encUnary_apply,
    List.length_replicate, residueWord_size]
  omega

end Front
