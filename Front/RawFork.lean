import Front.RawGroup
import Front.BranchStepSpec

namespace Front
variable {I X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {d a n l : ℕ}
    {r : Routing I X J d a l} {U : J → Finset X}
    {e : J ≃ Fin (2^a)} {p : ↥r.sels ≃ Fin (2^prefixWidth a)} {h : MergeMeta}
    {i : I ≃ Fin (2^(d+1))} {c : X ≃ Fin n}

theorem rawMerge_spec (ok : StepValid i c e r p h)
    (groups : metaGroups h = serial (groupOrder d a) (fun g => (groupOrder d a g).val))
    (selectors : h.2.1.2 = serial p (fun s => selectorLabel a s.val))
    {f : Finset (Slots a) ≃ Fin (2 ^ (prefixWidth a + 1))}
    (masks : metaMasks h = serial f (selectorLabel a))
    (L : Schedule d (Fin (2^d)) (Suffix l) (J × ↥r.sels) (r.sideSets U false))
    (R : Schedule d (Fin (2^d)) (Suffix l) (J × ↥r.sels) (r.sideSets U true))
    (Q : Schedule d (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels) (r.jointSets U))
    {m b u : ℕ} (j : L.network.Key ≃ Fin m) (s : R.network.Key ≃ Fin b)
    (w : Q.network.Key ≃ Fin u) :
    rawMerge branchStep h
      (rawSerial L (Equiv.refl _) (childIndex l) (sideOrder e p) j,
       rawSerial R (Equiv.refl _) (childIndex l) (sideOrder e p) s,
       rawSerial Q (Equiv.refl _) (childIndex l) (jointOrder e p) w) =
    rawSerial (.fork r L R Q) i c e (blockOrder (groupOrder d a) (childOrder f p j s w)) := by
  unfold rawMerge
  rw [groups,serial_keys,List.flatMap_map]
  unfold rawSerial
  refine Eq.trans ?_ (serial_flat (groupOrder d a) (childOrder f p j s w)
    (fun k => encodeReads ((Schedule.fork r L R Q).requests (rawRequest i c e) k))).symm
  apply congrArg (List.flatMap · (serial (groupOrder d a) id))
  funext g
  let z := (h,(groupOrder d a g).val)
  have hl := rawBranch_spec L (Equiv.refl _) (childIndex l) (sideOrder e p) j
    f (selectorLabel a) branchStep z (false,false)
    (r.side (parentRead i c e) false g) (branchStep_side ok g false)
  have hr := rawBranch_spec R (Equiv.refl _) (childIndex l) (sideOrder e p) s
    f (selectorLabel a) branchStep z (false,true)
    (r.side (parentRead i c e) true g) (branchStep_side ok g true)
  have hq := rawBranch_spec Q (Equiv.refl _) (childIndex l) (jointOrder e p) w
    p (fun v => selectorLabel a v.val) branchStep z (true,false)
    (r.joint (parentRead i c e) g) (branchStep_joint ok g)
  unfold rawSerial at hl hr hq
  dsimp only [rawGroup,childOrder,branchOrder,id_eq]
  rw [masks,selectors,hl,hr,hq,serial_joined,serial_joined]
  rfl

end Front
