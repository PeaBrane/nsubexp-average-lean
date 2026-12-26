import Front.DecodeSpec
import Front.DecodedRows

namespace Front

theorem takeIDs {k N : ℕ} (le : k ≤ N) :
    ((List.range N).filter fun i => decide (i < k)) = List.range k := by
  induction N, le using Nat.le_induction with
  | base =>
    exact List.filter_eq_self.mpr fun _ h => decide_eq_true (List.mem_range.mp h)
  | succ n hn ih =>
    rw [List.range_succ, List.filter_append, ih]
    simp [Nat.not_lt_of_ge hn]

theorem serial_indices {X : Type} {n : ℕ} (e : X ≃ Fin n) :
    serial e (fun j => (e j).val) = List.range n := by
  rw [serial_keys, serial_coords]

variable {I X J : Type} {n a d l k D : ℕ} {r : Routing I X J d a l}
    (i : I ≃ Fin (2^(d+1))) (c : X ≃ Fin n) (p : ↥r.sels ≃ Fin (2^prefixWidth a))
    (x : Routing.ChildPoints d l ≃ Fin k)

theorem decodedRows_spec
    (pair : r.pair = pairAt i)
    (left : ∀ j, (c (r.cut.symm (.inl j))).val = j.val)
    (right : ∀ j, (c (r.cut.symm (.inr j))).val = prefixWidth a + j.val)
    (numbers : ∀ s, bitNumber (r.labels s) = p s)
    (dim : n = prefixWidth a + l) (small : 2^(d+1) * n ≤ D) :
    decodedRows (2^(d+1)) n (prefixWidth a) (List.range (2^D))
      (serial x (pointLabel (Equiv.refl _) (childIndex l)))
      (serial p (fun s => viewLabel Fin.val (List.finRange l) (r.orient s.val))) =
      serial (r.parentOrder (groupOrder d a) x p) (pointLabel i c) := by
  have le : 2 ^ ((2^(d+1)-1)*prefixWidth a) ≤ 2 ^ D :=
    Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul (Nat.sub_le _ _) (by omega)).trans small)
  have groups : groupIDs (2^(d+1)) (prefixWidth a) (List.range (2^D)) =
      serial (groupOrder d a) (fun g => (groupOrder d a g).val) := by
    rw [groupIDs, takeIDs le, serial_indices]
  unfold decodedRows
  dsimp only [pairs]
  rw [groups, taggedViews_serial, ← serial_block x p, ← serial_block, serial_map,
    show n - prefixWidth a = l by omega]
  unfold serial
  apply congrArg List.ofFn
  funext j
  obtain ⟨⟨g,z,s⟩,rfl⟩ := (blockOrder (groupOrder d a) (blockOrder x p)).surjective j
  rw [Equiv.symm_apply_apply, ← r.parentOrder_assemble, Equiv.symm_apply_apply]
  exact decode_label (r := r) i c p pair left right numbers g s z

end Front
