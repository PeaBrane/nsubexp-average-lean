import Front.JoinActs
import Front.GroupSpec
import Front.TreeStep
import Front.TreeCard

namespace Front

variable {I X J : Type} {d a l k g t n n' n'' D : ℕ} (r : Routing I X J d a l)
    (L R : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels))
    (Q : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels))
    (b : GroupIndex d a ≃ Fin g) (p : ↥r.sels ≃ Fin t)
    (coord : Slots a ≃ Fin (prefixWidth a + 1)) (N : ℕ)
    (x y z : Routing.ChildPoints d l ≃ Fin k) (v : Routing.ChildPoints d l → SubsetLabel)
    (i : L.Key ≃ Fin n) (j : R.Key ≃ Fin n') (o : Q.Key ≃ Fin n'')
    {cs ds zs : RowCode}

/-- The three programs need only agree on a label for each point. Their
output orders may differ. The displayed input order also indexes the template. -/
theorem Network.join_spec (hv : Function.Injective v) (big : 2 ^ (prefixWidth a + 1) ≤ N)
    (small : Nat.card (Points I X) ≤ 2 ^ D)
    (hl : L.BoundedRows D d cs i x) (hr : R.BoundedRows D d ds j y)
    (hd : Q.BoundedRows D d zs o z) :
    let data := rankData coord r.order N r.sels p
    let run := joinRows ((g,data),siblings x y z v n n' n'' cs ds zs)
    ∃ f : Finset (Slots a) ≃ Fin (2 ^ (prefixWidth a + 1)),
      subsetTable data.1.1 data.1.2 = serial f (labelSet (fun i => (coord i).val) r.order) ∧
      (Network.join r L R Q).BoundedRows D (d+1) run
        (blockOrder b (childOrder f p i j o)) (r.parentOrder b x p) := by
  have ratio : 2 ^ (prefixWidth a + 1) = 2*t := by
    have ht := Fintype.card_congr p.symm
    rw [Fintype.card_fin, r.selCount] at ht
    rw [ht, pow_succ']
  obtain ⟨f,tab,depth,width,act⟩ :=
    groupRows_spec x y z v r.sels p coord r.order N hv r.order_length r.once r.cover big ratio
      (l := L.restore) (r := R.restore) (q := Q.restore)
      (i := i) (j := j) (a := o) hl.2.2 hr.2.2 hd.2.2 hl.2.1 hr.2.1 hd.2.1
  refine ⟨f,tab,?_,?_,Network.join_acts r b x p L R Q _ act⟩
  · simp only [joinRows, repeatRows_length]
    exact depth.trans (depthLimit_step hl.1 hr.1 hd.1 (Nat.succ_le_succ (r.prefix_le small)))
  · refine (width.repeated g).mono ?_
    rw [Nat.mul_left_comm g]
    exact Nat.mul_le_mul_right _ (widthFactor_step d)

end Front
