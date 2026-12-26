import Front.ChildCorrect
import Front.MergeFacts

namespace Front

variable {I X J : Type} [Fintype I] [Fintype X] [Fintype J] [DecidableEq X]
    {d n a l D m b u k : ℕ}

/-- Local correctness keeps both orders explicit. In particular, the same
mask table permutation is available for generating the input requests. -/
theorem childMerge_spec
    (i : I ≃ Fin (2^(d+1))) (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) (U : J → Finset X)
    (r : Routing I X J d a l) (p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)) (tables : RouteTables)
    (small : 2^(d+1) * n ≤ D) (dim : n = prefixWidth a + l)
    (pair : r.pair = pairAt i)
    (left : ∀ j, (c (r.cut.symm (.inl j))).val = j.val)
    (right : ∀ j, (c (r.cut.symm (.inr j))).val = prefixWidth a + j.val)
    (gen : r.Generated e p (2 ^ D) tables)
    (L R : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels))
    (Q : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels))
    {j : L.Key ≃ Fin m} {s : R.Key ≃ Fin b} {w : Q.Key ≃ Fin u}
    {x y z : Routing.ChildPoints d l ≃ Fin k} {cl cr cq : ChildCode}
    (hl : ChildCorrect L D (Equiv.refl _) (childIndex l) j x cl)
    (hr : ChildCorrect R D (Equiv.refl _) (childIndex l) s y cr)
    (hq : ChildCorrect Q D (Equiv.refl _) (childIndex l) w z cq) :
    let h : MergeMeta := ((d,nodeInput e c U),tables)
    ∃ f : Finset (Slots a) ≃ Fin (2 ^ (prefixWidth a + 1)),
      metaMasks h = serial f (selectorLabel a) ∧
      ChildCorrect (Network.join r L R Q) D i c
        (blockOrder (groupOrder d a) (childOrder f p j s w))
        (r.parentOrder (groupOrder d a) x p) (childMerge (h,cl,cr,cq)) := by
  intro h
  obtain ⟨big,players,groups,selectors⟩ := mergeFacts c e U r p tables small dim gen
  have card : Nat.card (Points I X) ≤ 2 ^ D := by
    rw [points_count i c]
    exact Nat.pow_le_pow_right (by decide) small
  let v := pointLabel (Equiv.refl (Fin (2^d))) (childIndex l)
  obtain ⟨f,tab,rows⟩ := Network.join_spec r L R Q (groupOrder d a) p (slotIndex a) (2^D)
    x y z v j s w (pointLabel_injective _ _) big card hl.2.2 hr.2.2 hq.2.2
  have masks : metaMasks h = serial f (selectorLabel a) := by
    change subsetTable tables.1.1.1 tables.1.1.2 = _
    rw [gen.ranks, gen.order]
    simpa only [gen.order, selectorLabel] using tab
  have grp : (metaGroups h).length = 2 ^ ((2^(d+1)-1)*prefixWidth a) := by
    rw [groups, serial_length]
  have sels : tables.1.2.length = 2 ^ prefixWidth a := by
    change tables.1.2 = _ at selectors
    rw [selectors, serial_length]
  refine ⟨f,masks,?_,?_,?_⟩
  · simp only [childMerge, grp, masks, serial_length, hl.1, hr.1, hq.1]
    exact congrArg (fun t => 2 ^ ((2^(d+1)-1)*prefixWidth a) *
      (2 ^ (prefixWidth a + 1) * m + 2 ^ (prefixWidth a + 1) * b + t*u)) sels
  · have ids : metaIDs h = List.range (2^D) := congrArg (fun z : RankData => z.1.2) gen.ranks
    change decodedRows (metaPlayers h) n (prefixWidth a) (metaIDs h) cl.1.2 tables.2.2 = _
    rw [players, ids, hl.2.1, gen.views]
    exact decodedRows_spec (r := r) i c p x pair left right gen.numbers dim small
  · have ws : (cl,cr,cq) = siblings x y z v m b u cl.2 cr.2 cq.2 := by
      rw [siblings, ← hl.1, ← hr.1, ← hq.1]
      simp only [v, ← hl.2.1, ← hr.2.1, ← hq.2.1]
    change Network.BoundedRows _ _ _ (joinRows (((metaGroups h).length,tables.1),cl,cr,cq)) _ _
    rw [grp,gen.ranks,ws]
    exact rows

end Front
