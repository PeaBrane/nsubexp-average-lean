import Front.LaneCode

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem lane_args (ls : LaneCode) (xs ys : List ℕ) (l : LaneLayer) (hl : l ∈ ls)
    (count : ys.length ≤ stateCount ls xs) (width : wordMax ys ≤ stateWidth ls xs)
    (size : (encList encNat ys).length ≤ stateSize ls xs) :
    laneWidth (ys, l) ≤ lanePassWidth ls xs ∧ laneVolume (ys, l) ≤ lanePassVolume ls xs := by
  have encoded : (encLaneLayer l).length ≤ (encLaneCode ls).length := by
    refine le_trans ?_ (length_encList_sublist encLaneLayer (List.singleton_sublist.2 hl))
    simp [Cslib.Encoding.length_encList] <;> omega
  have gates : l.2.length ≤ (encLaneCode ls).length := by
    refine le_trans ?_ encoded
    rw [encLaneLayer, Cslib.Encoding.length_encProd, Cslib.Encoding.length_encList]
    omega
  have target : l.1.2.2 ≤ targetMax ls :=
    le_listMax (f := fun t : LaneLayer ↦ t.1.2.2) hl
  constructor
  · simp only [laneWidth, lanePassWidth]
    refine Nat.add_le_add ?_ ?_
    · rw [Nat.add_right_comm]
      exact Nat.add_le_add (le_listMax (f := instWidth) hl) width
    · apply Nat.size_le.mpr
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add count gates) target) target).trans_lt
        (Nat.lt_size_self _)
  · simp only [laneVolume, encLaneInput, Cslib.Encoding.length_encProd, lanePassVolume]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 size) le_rfl)
      encoded) target

end Front
