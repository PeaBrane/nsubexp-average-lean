import Front.LiftSpec
import Front.AcceptSpec

namespace Front
variable {I X J : Type} [Fintype J] {d a n l : ℕ} {r : Routing I X J d a l}
    {e : J ≃ Fin (2^a)} {p : ↥r.sels ≃ Fin (2^prefixWidth a)} {h : MergeMeta}
    {i : I ≃ Fin (2^(d+1))} {c : X ≃ Fin n}

theorem branchStep_side (ok : StepValid i c e r p h) (g : GroupIndex d a) (b : Bool)
    (A : Finset (Slots a)) (t : J × ↥r.sels) (v : Fin (2^d)) (x : Routing.ChildPoints d l) :
    branchStep ((h,(groupOrder d a g).val),(false,b),selectorLabel a A)
      (rawRequest (Equiv.refl _) (childIndex l) (sideOrder e p) t v x) =
        r.side (parentRead i c e) b g A t v x := by
  have high : (sideOrder e p t).val >>> prefixWidth a = (e t.1).val := (unpackOrder e p t).1
  have low : (sideOrder e p t).val % 2^prefixWidth a = (p t.2).val := (unpackOrder e p t).2
  simp only [branchStep, rawRequest, ok.dims, Bool.false_eq_true, if_false, Equiv.refl_apply,
    high, low, ok.sel, sideAccept_spec _ _ (ok.mask t.1), Routing.side, sideFactors]
  split
  · exact liftSlot_eq ok g (false,b) (selectorLabel a A) _ v x b t.1 t.2
  · rfl

theorem branchStep_joint (ok : StepValid i c e r p h) (g : GroupIndex d a)
    (A : ↥r.sels) (t : J × ↥r.sels × ↥r.sels) (v : Fin (2^d)) (x : Routing.ChildPoints d l) :
    branchStep ((h,(groupOrder d a g).val),(true,false),selectorLabel a A.val)
      (rawRequest (Equiv.refl _) (childIndex l) (jointOrder e p) t v x) =
        r.joint (parentRead i c e) g A t v x := by
  have eq : (jointOrder e p t).val = (blockOrder (blockOrder e p) p ((t.1,t.2.1),t.2.2)).val := by
    change (blockOrder e (blockOrder p p) (t.1,t.2.1,t.2.2)).val = _
    simp only [blockOrder_index]
    ring
  obtain ⟨high,low⟩ := unpackOrder (blockOrder e p) p ((t.1,t.2.1),t.2.2)
  rw [← eq] at high low
  obtain ⟨parent,sel⟩ := unpackOrder e p (t.1,t.2.1)
  simp only [branchStep,rawRequest,ok.dims,if_true,Equiv.refl_apply,high,low,parent,sel,
    ok.sel,jointAccept_spec _ _ (ok.mask t.1),Routing.joint,jointFactors]
  split
  · rw [← liftSlot_eq ok g (true,false) (selectorLabel a A.val) (jointOrder e p t).val
        v x false t.1 t.2.1,
      ← liftSlot_eq ok g (true,false) (selectorLabel a A.val) (jointOrder e p t).val
        v x true t.1 t.2.2]
    rfl
  · rfl

end Front
