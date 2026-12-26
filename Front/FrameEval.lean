import Front.FrameStep

namespace Front

variable {R : Type} [CommRing R] {n m : ℕ} {cs : RowCode}

/-- Values in the middle block are needed only on valid inputs.
Both neighbors are preserved, with the right block shifted to the new end. -/
theorem Wired.frame_eval (w : Wired n cs m) (left right : ℕ) (v x : ℕ → R)
    (input : ∀ j < n, v (left+j) = x j) :
    let y := evalRow (frameRows left right cs) v
    (∀ i < left, y i = v i) ∧
    (∀ i < m, y (left+i) = evalRow cs x i) ∧
    (∀ i < right, y (left+m+i) = v (left+n+i)) := by
  induction w generalizing v x with
  | nil n => exact ⟨fun _ _ => rfl, input, fun _ _ => rfl⟩
  | @cons n m gs cs valid tail ih =>
    let u := gateStep v (frameLayer left right (n,gs)).2
    have mid (i : ℕ) (hi : i < gs.length) : u (left+i) = gateStep x gs i := by
      rw [show u (left+i) = _ from frameStep_mid left right (n,gs) v i hi]
      have ok := valid gs[i] (List.getElem_mem hi)
      change gateStep (fun j => v (left+j)) gs i = _
      simp only [gateStep, dite_eq_left hi, input _ ok.1, input _ ok.2]
    obtain ⟨hl,hm,hr⟩ := ih u (gateStep x gs) mid
    exact ⟨fun i hi => (hl i hi).trans (frameStep_left left right (n,gs) v i hi),
      hm, fun i hi => (hr i hi).trans (frameStep_right left right (n,gs) v i hi)⟩

end Front
