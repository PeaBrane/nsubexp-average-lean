import Front.NodeRule

namespace Front
open Finset

variable {I X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {a n d s D : ℕ}

theorem node_size (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) (U : J → Finset X)
    (hu : ∀ j, s ≤ (U j).card) : s ≤ n := by
  have bound := (hu (e.symm ⟨0,Nat.two_pow_pos _⟩)).trans (card_le_univ _)
  rw [Fintype.card_congr c, Fintype.card_fin] at bound
  exact bound

private theorem renumber {m : ℕ} (c : X ≃ Fin n) (h : n = m) (x : X) :
    (c.trans (finCongr h) x).val = (c x).val := by
  subst m
  rfl

/-- Recover a route and the three smaller subproblems directly from a call
to the split program, keeping the parent player and coordinate orders. -/
theorem valid_split (i : I ≃ Fin (2 ^ (d+1))) (c : X ≃ Fin n) (e : J ≃ Fin (2 ^ a))
    (U : J → Finset X) (ha : 1 ≤ a) (hu : ∀ j, s ≤ (U j).card)
    (room : 2^14 * (2^(d+1))^11 * a ≤ s) (width : 2 ^ (d+1) * n ≤ D) :
    let z := splitNode (nodeInput e c U, List.range (2^D))
    let s' := (s - prefixWidth a) / 4
    ∃ (l : ℕ) (r : Routing I X J d a l) (p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)),
      n = prefixWidth a + l ∧ r.pair = pairAt i ∧
      (∀ j, (c (r.cut.symm (.inl j))).val = j.val) ∧
      (∀ j, (c (r.cut.symm (.inr j))).val = prefixWidth a + j.val) ∧
      r.Generated e p (2 ^ D) z.1 ∧
      z.2.1 = nodeInput (sideOrder e p) (childIndex l) (r.sideSets U false) ∧
      z.2.2.1 = nodeInput (sideOrder e p) (childIndex l) (r.sideSets U true) ∧
      z.2.2.2 = nodeInput (jointOrder e p) (childIndex l) (r.jointSets U) ∧
      (∀ v t, s' ≤ (r.sideSets U v t).card) ∧ (∀ t, s' ≤ (r.jointSets U t).card) ∧
      2^d * (l*2) ≤ D ∧ 2^14 * (2^d)^11 * (a + 2 * prefixWidth a) ≤ s' := by
  have sn := node_size c e U hu
  have nd := (Nat.le_mul_of_pos_left n (Nat.two_pow_pos _)).trans width
  rw [pow_succ' (2 : ℕ) d] at room
  obtain ⟨big,next⟩ := descend_omissions _ _ _ Nat.one_le_two_pow ha room
  let l := n - prefixWidth a
  have dim : n = prefixWidth a + l := by unfold l; omega
  let coord := c.trans (finCongr dim)
  have wide : 2 ^ (prefixWidth a + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
  have fit : 2 ^ l ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
  have spec := splitNode_spec (pairAt i) (cutAt coord) e coord (cutAt_right coord)
    U hu big wide fit
  rw [show nodeInput e coord U = _ from nodeInput_cast e c U dim] at spec
  obtain ⟨r,p,pair,cut,gen,left,right,diag,side,joint⟩ := spec
  have val (x : X) : (coord x).val = (c x).val := renumber c dim x
  refine ⟨l,r,p,dim,pair,?_,?_,gen,left,right,diag,side,joint,?_,next⟩
  · intro j
    rw [cut, ← val]
    exact cutAt_left (h := prefixWidth a) (l := l) coord j
  · intro j
    rw [cut, ← val]
    exact cutAt_right (h := prefixWidth a) (l := l) coord j
  · rw [Nat.mul_comm l, ← Nat.mul_assoc, ← pow_succ]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le n _)).trans width

end Front
