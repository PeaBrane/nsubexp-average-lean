import Front.LaneCode

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem lane_state (ls : LaneCode) (xs : List ℕ) (i : ℕ) :
    ((ls.take i).foldl laneStep xs).length ≤ stateCount ls xs ∧
      wordMax ((ls.take i).foldl laneStep xs) ≤ stateWidth ls xs := by
  let ok (ys : List ℕ) := ys.length ≤ stateCount ls xs ∧ wordMax ys ≤ stateWidth ls xs
  have step (ys : List ℕ) (l : LaneLayer) (hl : l ∈ ls) : ok (laneStep ys l) := by
    constructor
    · rw [laneStep_length]
      have count : l.1.2.2 ≤ targetMax ls := le_listMax (f := fun t : LaneLayer ↦ t.1.2.2) hl
      exact count.trans (Nat.le_add_left _ _)
    · have bits : l.1.1 ≤ instWidth l := by
        simp only [instWidth, encLaneHeader, Cslib.Encoding.length_encProd,
          Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
        omega
      have width : l.1.1 ≤ widthMax ls := bits.trans (le_listMax (f := instWidth) hl)
      exact (laneStep_width ys l).trans (Nat.succ_le_succ (width.trans (Nat.le_add_left _ _)))
  have go (ts : List LaneLayer) :
      (∀ l ∈ ts, l ∈ ls) → ∀ ys, ok ys → ok (ts.foldl laneStep ys) := by
    induction ts with
    | nil => exact fun _ _ h ↦ h
    | cons l ts ih =>
      intro sub ys _
      exact ih (fun t ht ↦ sub t (List.mem_cons_of_mem _ ht)) (laneStep ys l)
        (step ys l (sub l List.mem_cons_self))
  exact go (ls.take i) (fun _ h ↦ List.mem_of_mem_take h) xs
    ⟨Nat.le_add_right _ _, (Nat.le_add_right _ _).trans (Nat.le_succ _)⟩

theorem lane_state_size (ls : LaneCode) (xs : List ℕ) (i : ℕ) :
    (encList encNat ((ls.take i).foldl laneStep xs)).length ≤ stateSize ls xs := by
  obtain ⟨count, width⟩ := lane_state ls xs i
  refine (length_encList_le encNat ((ls.take i).foldl laneStep xs)
    (b := stateWidth ls xs) ?_).trans (Nat.mul_le_mul_right _ count)
  intro x hx
  exact (le_listMax (f := fun y ↦ (encNat y).length) hx).trans width

end Front
