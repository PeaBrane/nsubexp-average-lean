import Front.NodeProgram

namespace Front
open SumsOfProducts

theorem root_room {p : ℕ} (h : Fits p) :
    2^14 * blockCount p ^ 11 * termWidth (blockCount p) ≤ coreLen p :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2 : ℕ)^14 ≤ 2^16))
    (termWidth_bound h.large)

private theorem root_count (n k : ℕ) :
    ((List.range n).filter (fun i => decide (i < k))).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases lt : n < k <;> simp [lt] <;> omega

theorem rootNode_spec {p : ℕ} (h : Fits p)
    (e : ChunkTerm (blockCount p) ≃ Fin (2 ^ termWidth (blockCount p))) :
    rootNode (p, List.range (2 ^ coreBits p)) =
      nodeInput e (Equiv.refl (Fin (coreLen p))) (fun _ => Finset.univ) := by
  have pos : 0 < blockCount p := lt_of_lt_of_le (by decide : 0 < 2) h.large
  have room : termWidth (blockCount p) ≤ coreLen p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2^14 * blockCount p ^ 11 by positivity)).trans
      (root_room h)
  have big : 2 ^ termWidth (blockCount p) ≤ 2 ^ coreBits p :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (room.trans (Nat.le_mul_of_pos_left _ pos))
  simp only [rootNode, nodeInput, orderedSets, ordered_univ]
  rw [serial_keys e]
  simp only [List.map_const', serial_length, root_count, min_eq_right big]

end Front
