import Front.JoinSpec
import Front.TreeLeaf

namespace Front

variable {I X J : Type} {d a l D : ℕ}

theorem Network.join_rows (r : Routing I X J d a l)
    (L R : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels))
    (Q : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels))
    (small : Nat.card (Points I X) ≤ 2 ^ D)
    (hl : L.HasRows D d) (hr : R.HasRows D d) (hd : Q.HasRows D d) :
    (Network.join r L R Q).HasRows D (d+1) := by
  obtain ⟨cs,n,i,x,lc⟩ := hl
  obtain ⟨ds,n',j,y,rc⟩ := hr
  obtain ⟨zs,n'',o,z,dc⟩ := hd
  let coord : Slots a ≃ Fin (prefixWidth a+1) := Fintype.equivFinOfCardEq (slot_count a)
  let b := Fintype.equivFin (GroupIndex d a)
  let p := Fintype.equivFin ↥r.sels
  let v : Routing.ChildPoints d l → SubsetLabel := fun s => [(x s).val]
  have hv : Function.Injective v := by
    intro s t eq
    apply x.injective
    apply Fin.ext
    simpa only [v, List.cons.injEq, and_true] using eq
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (r.prefix_le small))
  obtain ⟨f,_,ok⟩ :=
    Network.join_spec r L R Q b p coord (2^(D+1)) x y z v i j o hv big small lc rc dc
  unfold Network.HasRows
  rw [← r.tree_card]
  exact ⟨_,_,_,_,ok⟩

/-- Every fixed schedule has a bounded row circuit. This theorem allows
finite choices of labels and does not assert a uniform way of producing them. -/
theorem Schedule.hasRows {U : J → Finset X} (tree : Schedule d I X J U)
    [fx : Fintype X] [dx : DecidableEq X] [fj : Fintype J]
    (small : Nat.card (Points I X) ≤ 2 ^ D) : tree.network.HasRows D d := by
  revert fx dx fj
  induction tree with
  | leaf i unique xs once cover a terms room =>
    intro _ _ _
    exact Network.base_rows _ i unique xs once cover a terms room small
  | fork r left right diag ihL ihR ihD =>
    intro _ _ _
    have sub := r.child_le.trans small
    exact Network.join_rows r left.network right.network diag.network small
      (ihL sub) (ihR sub) (ihD sub)

end Front
