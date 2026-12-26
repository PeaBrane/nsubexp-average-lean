import Front.LocalActs
import Front.TreeBudget

namespace Front

variable {I X J : Type} {d a l k g t : ℕ} (r : Routing I X J d a l)
    (b : GroupIndex d a ≃ Fin g) (x : Routing.ChildPoints d l ≃ Fin k) (p : ↥r.sels ≃ Fin t)

def Routing.parentOrder : Points I X ≃ Fin (g*(k*t)) :=
  let swap : (GroupIndex d a × ↥r.sels) × Routing.ChildPoints d l ≃
      GroupIndex d a × Routing.ChildPoints d l × ↥r.sels :=
    ⟨fun y => (y.1.1,y.2,y.1.2), fun y => ((y.1,y.2.2),y.2.1), fun _ => rfl, fun _ => rfl⟩
  r.assemble.symm.trans (swap.trans (blockOrder b (blockOrder x p)))

theorem Routing.parentOrder_assemble (j : GroupIndex d a) (s : ↥r.sels)
    (z : Routing.ChildPoints d l) :
    r.parentOrder b x p (r.assemble ((j,s),z)) = blockOrder b (blockOrder x p) (j,z,s) := by
  simp only [Routing.parentOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable (L R : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels))
    (Q : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels))

theorem Network.join_acts {n : ℕ} {cs : RowCode}
    (i : Branches (Finset (Slots a) × L.Key) (Finset (Slots a) × R.Key)
      (↥r.sels × Q.Key) ≃ Fin n)
    (ok : Acts cs i (blockOrder x p) (groupOp r.sels r.order L.restore R.restore Q.restore)) :
    (Network.join r L R Q).Implements (repeatRows g cs) (blockOrder b i)
      (r.parentOrder b x p) := by
  have all := ok.blocks b
  refine ⟨all.1, ?_⟩
  intro T _ v y
  obtain ⟨⟨⟨j,s⟩,z⟩,rfl⟩ := r.assemble.surjective y
  rw [r.parentOrder_assemble, all.2]
  simp only [Network.join, Routing.combine, Equiv.symm_apply_apply]
  rfl

end Front
