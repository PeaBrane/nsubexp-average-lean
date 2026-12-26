import Front.Lane

namespace Front

theorem lane_parts (q a : ℕ) (u : Fin (2 ^ q)) :
    ((a * 2 ^ q + u.val) >>> q) = a ∧ (a * 2 ^ q + u.val) % 2 ^ q = u.val := by
  let rows := Equiv.refl (Fin (a + 1))
  let copies := Equiv.refl (Fin (2 ^ q))
  let r : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
  have hi := productOrder_fst rows copies ((productOrder rows copies).symm (r, u))
  have lo := productOrder_snd rows copies ((productOrder rows copies).symm (r, u))
  rw [Equiv.apply_symm_apply, productOrder_index] at hi lo
  rw [Nat.shiftRight_eq_div_pow]
  exact ⟨hi.symm, lo.symm⟩

theorem lane_index_lt {n : ℕ} (q : ℕ) (j : Fin n) (u : Fin (2 ^ q)) :
    j.val * 2 ^ q + u.val < n * 2 ^ q := by
  have bound := Nat.mul_le_mul_right (2 ^ q) (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at bound
  omega

/-- The low address bits select the same copy at the gate and at both of its inputs. -/
theorem laneStep_value (b q : ℕ) (gs : List LaneGate) (xs : List ℕ)
    (j : Fin gs.length) (u : Fin (2 ^ q)) :
    (↑((laneStep xs ((b, q, gs.length * 2 ^ q), gs)).getD (j.val * 2 ^ q + u.val) 0) :
      ZMod (2 ^ b)) =
        ringOp (gs.get j).1
          (↑(xs.getD ((gs.get j).2.1 * 2 ^ q + u.val) 0) : ZMod (2 ^ b))
          (↑(xs.getD ((gs.get j).2.2 * 2 ^ q + u.val) 0) : ZMod (2 ^ b)) := by
  obtain ⟨hi, lo⟩ := lane_parts q j.val u
  have gate : gateAt ((b, q, gs.length * 2 ^ q), gs) (j.val * 2 ^ q + u.val) = gs.get j := by
    change gs.getD ((j.val * 2 ^ q + u.val) >>> q) emptyGate = gs.get j
    rw [hi]
    exact (List.getElem_eq_getD (h := j.isLt) emptyGate).symm
  have h : j.val * 2 ^ q + u.val < (laneStep xs ((b, q, gs.length * 2 ^ q), gs)).length := by
    rw [laneStep_length]
    exact lane_index_lt q j u
  rw [← List.getElem_eq_getD (h := h) 0]
  simp only [laneStep, List.getElem_map, List.getElem_range, evalLane, gate, laneRead, lo,
    residueWord_cast, residueOp_cast]

end Front
