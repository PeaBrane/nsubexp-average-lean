import Front.NodeProgram

namespace Front

def pairAt {I : Type} {d : ℕ} (i : I ≃ Fin (2^(d+1))) : I ≃ PairWords d :=
  i.trans ((childIndex (2^d)).trans (finCongr (pow_succ (2 : ℕ) d).symm)).symm

theorem pairAt_val {I : Type} {d : ℕ} (i : I ≃ Fin (2^(d+1))) (x : PairWords d) :
    (i ((pairAt i).symm x)).val = copyIndex x.1.val x.2 := by
  change (i (i.symm (finCongr (pow_succ (2 : ℕ) d).symm (childIndex (2^d) x)))).val = _
  rw [Equiv.apply_symm_apply]
  exact childIndex_val x

def cutAt {X : Type} {h l : ℕ} (c : X ≃ Fin (h+l)) : X ≃ Fin h ⊕ Fin l :=
  c.trans finSumFinEquiv.symm

theorem cutAt_right {X : Type} {h l : ℕ} (c : X ≃ Fin (h+l)) (j : Fin l) :
    (c ((cutAt c).symm (.inr j))).val = h + j.val :=
  congrArg Fin.val (c.apply_symm_apply (finSumFinEquiv (.inr j : Fin h ⊕ Fin l)))

theorem cutAt_left {X : Type} {h l : ℕ} (c : X ≃ Fin (h+l)) (j : Fin h) :
    (c ((cutAt c).symm (.inl j))).val = j.val :=
  congrArg Fin.val (c.apply_symm_apply (finSumFinEquiv (.inl j : Fin h ⊕ Fin l)))

theorem nodeInput_cast {J X : Type} [DecidableEq X] {a n m : ℕ}
    (e : J ≃ Fin (2^a)) (c : X ≃ Fin n) (U : J → Finset X) (h : n = m) :
    nodeInput e (c.trans (finCongr h)) U = nodeInput e c U := by
  subst m
  rfl

end Front
