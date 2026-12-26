import Front.PointProgram

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem pointLabel_leaf {I X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (i : I ≃ Fin 1) (c : X ≃ Fin n) (u : I) (x : Points I X) :
    pointLabel i c x = orderedLabel c (readSubset u x) := by
  have unique (j : Fin 1) : i.symm j = u := i.injective (Subsingleton.elim _ _)
  have test (y : X) : pointTest i c x (0, (c y).val) = decide (y ∈ readSubset u x) := by
    apply Bool.eq_iff_iff.mpr
    simp [pointTest, (c y).isLt, unique, readSubset]
  have pos : pointPositions 1 n = (serial c id).map (fun y => (0, (c y).val)) := by
    rw [pointPositions, ← serial_coords c]
    simp [pairs, show List.range 1 = [0] by decide, List.map_map, Function.comp_def]
  rw [pointLabel, pos, List.filter_map, List.map_map, orderedLabel, labelSet]
  simp only [Function.comp_def, test, flatPosition, zero_mul, zero_add]

private theorem point_pair_length {A B : Type} (xs : List A) (ys : List B) :
    (pairs xs ys).length = xs.length * ys.length := by
  unfold pairs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem pointLabel_size {I X : Type} {m n D : ℕ} (i : I ≃ Fin m) (c : X ≃ Fin n)
    (x : Points I X) (le : m*n ≤ D) :
    (encSubsetLabel (pointLabel i c x)).length ≤ D * (2 * (D+1) + 1) := by
  have len : (pointLabel i c x).length ≤ D := by
    rw [pointLabel, List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [pointPositions, point_pair_length, List.length_range, List.length_range]
    exact le
  have entry (k : ℕ) (hk : k ∈ pointLabel i c x) : (encNat k).length ≤ D + 1 := by
    unfold pointLabel pointPositions pairs at hk
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
    obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    have small : flatPosition n (r, s) < D := calc
      _ < r * n + n := Nat.add_lt_add_left (List.mem_range.mp hs) _
      _ = (r + 1) * n := (Nat.succ_mul r n).symm
      _ ≤ m * n := Nat.mul_le_mul_right _ (List.mem_range.mp hr)
      _ ≤ D := le
    have bits := length_encNat_le_of_lt_two_pow (small.trans Nat.lt_two_pow_self)
    omega
  exact (length_encList_le encNat _ entry).trans (Nat.mul_le_mul_right _ len)

end Front
