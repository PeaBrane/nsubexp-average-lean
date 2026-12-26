import Front.RawFork
import Front.ChildSpec

namespace Front

theorem compilerTraversal_rules (D : ℕ) :
    (compilerTraversal branchStep).Rules (resultGood D) D := by
  constructor
  · intro I X J _ _ _ _ n a i c e U le room
    exact result_leaf i c e U le room
  · intro I X J _ _ _ _ d n a l i c e U r p tables cl cr cq small dim pair left right gen
      goodl goodr goodq
    obtain ⟨L,ml,j,x,hl,reqL⟩ := goodl
    obtain ⟨R,mr,s,y,hr,reqR⟩ := goodr
    obtain ⟨Q,mq,w,z,hq,reqQ⟩ := goodq
    obtain ⟨f,masks,rows⟩ := childMerge_spec i c e U r p tables small dim pair left right gen
      L.network R.network Q.network hl hr hq
    obtain ⟨out,ok⟩ := rows.reindex (b := Nat.card (Points I X)) rfl
    obtain ⟨_,_,groups,selectors⟩ := mergeFacts c e U r p tables small dim gen
    have valid := stepValid_of_generated U small dim pair left right gen
    refine ⟨.fork r L R Q,_,blockOrder (groupOrder d a) (childOrder f p j s w),out,ok,?_⟩
    change rawMerge branchStep ((d,nodeInput e c U),tables) (cl.2,cr.2,cq.2) = _
    rw [reqL,reqR,reqQ]
    exact rawMerge_spec valid groups selectors masks L R Q j s w

end Front
