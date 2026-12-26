import Front.GateShape
import Front.RepeatGet

namespace Front

private theorem gateStep_of_get {R : Type} [CommRing R] (x : ℕ → R)
    {gs : List LaneGate} {i : ℕ} {a : LaneGate} (h : gs[i]? = some a) :
    gateStep x gs i = ringOp a.1 (x a.2.1) (x a.2.2) := by
  by_cases hi : i < gs.length
  · rw [List.getElem?_eq_getElem hi] at h
    rw [gateStep, dif_pos hi, Option.some.inj h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
    cases h

/-- Each row of the replicated circuit agrees with evaluation on that row alone. -/
theorem Wired.repeat_eval {n m : ℕ} {cs : RowCode} (w : Wired n cs m) {R : Type} [CommRing R]
    {rows : ℕ} (r : Fin rows) (z x : ℕ → R) (hz : ∀ j < n, z (r.val * n + j) = x j)
    (i : ℕ) (hi : i < m) :
    (cs.map (repeatLayer rows)).foldl gateStep z (r.val * m + i) =
      (cs.map Prod.snd).foldl gateStep x i := by
  revert z x hz i hi
  induction w with
  | nil n =>
    intro z x hz i hi
    exact hz i hi
  | @cons n m gs cs valid tail ih =>
    intro z x hz i hi
    simp only [List.map_cons, List.foldl_cons]
    refine ih (gateStep z (repeatLayer rows (n, gs))) (gateStep x gs) ?_ i hi
    intro j hj
    have bounds := valid gs[j] (List.getElem_mem hj)
    have moved : (repeatLayer rows (n, gs))[r.val * gs.length + j]? =
        some (moveGate (r.val * n) gs[j]) := repeatLayer_get (n, gs) r j hj
    rw [gateStep_of_get z moved, gateStep, dif_pos hj]
    simp only [moveGate, hz _ bounds.1, hz _ bounds.2]

end Front
