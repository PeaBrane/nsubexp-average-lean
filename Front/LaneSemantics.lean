import Front.LaneCorrect

namespace Front

abbrev GateCode := List (List LaneGate)

def arrange (b q : ℕ) (gs : List LaneGate) : LaneLayer :=
  ((b, q, gs.length * 2 ^ q), gs)

def gateStep {R : Type} [CommRing R] (x : ℕ → R) (gs : List LaneGate) (i : ℕ) : R :=
  if h : i < gs.length then ringOp gs[i].1 (x gs[i].2.1) (x gs[i].2.2) else 0

private theorem arrange_step (b q : ℕ) (gs : List LaneGate) (xs : List ℕ) (u : Fin (2 ^ q)) :
    (fun i : ℕ ↦ (↑((laneStep xs (arrange b q gs)).getD (i * 2 ^ q + u.val) 0) : ZMod (2 ^ b))) =
      gateStep (fun j ↦ (↑(xs.getD (j * 2 ^ q + u.val) 0) : ZMod (2 ^ b))) gs := by
  funext i
  by_cases hi : i < gs.length
  · rw [gateStep, dif_pos hi]
    exact laneStep_value b q gs xs ⟨i, hi⟩ u
  · have outside : (laneStep xs (arrange b q gs)).length ≤ i * 2 ^ q + u.val := by
      rw [laneStep_length]
      exact (Nat.mul_le_mul_right (2 ^ q) (Nat.le_of_not_lt hi)).trans (Nat.le_add_right _ _)
    rw [gateStep, dif_neg hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none outside]

/-- Each copy executes the same gate sequence independently, with zero for missing inputs. -/
theorem arrange_eval (b q : ℕ) (cs : GateCode) (xs : List ℕ) (u : Fin (2 ^ q)) (i : ℕ) :
    (↑(((cs.map (arrange b q)).foldl laneStep xs).getD (i * 2 ^ q + u.val) 0) : ZMod (2 ^ b)) =
      cs.foldl gateStep (fun j ↦ (↑(xs.getD (j * 2 ^ q + u.val) 0) : ZMod (2 ^ b))) i := by
  induction cs generalizing xs with
  | nil => rfl
  | cons gs cs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, arrange_step b q gs xs u]

end Front
