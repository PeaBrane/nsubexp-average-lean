import Front.RankShape
import Front.RankIO

namespace Front

def blockOrder {A B : Type} {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m) : A × B ≃ Fin (n*m) :=
  (Equiv.prodCongr e f).trans finProdFinEquiv

theorem blockOrder_index {A B : Type} {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m) (a : A) (b : B) :
    (blockOrder e f (a,b)).val = (e a).val * m + (f b).val := by
  change (f b).val + m * (e a).val = _
  rw [Nat.add_comm, Nat.mul_comm]

variable {I X J : Type} {d a l rows t : ℕ} (r : Routing I X J d a l)
    (e : GroupIndex d a × Routing.ChildPoints d l ≃ Fin rows) (p : ↥r.sels ≃ Fin t)

def Routing.combineOrder : Points I X ≃ Fin (rows*t) :=
  let swap : (GroupIndex d a × ↥r.sels) × Routing.ChildPoints d l ≃
      (GroupIndex d a × Routing.ChildPoints d l) × ↥r.sels :=
    ⟨fun x => ((x.1.1,x.2),x.1.2), fun y => ((y.1.1,y.2),y.1.2), fun _ => rfl, fun _ => rfl⟩
  r.assemble.symm.trans (swap.trans (blockOrder e p))

theorem Routing.combineOrder_index (b : GroupIndex d a) (s : ↥r.sels)
    (z : Routing.ChildPoints d l) :
    (r.combineOrder e p (r.assemble ((b,s),z))).val = (e (b,z)).val*t + (p s).val := by
  simp only [Routing.combineOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact blockOrder_index e p (b,z) s

include e p in
theorem Routing.combine_count : rows * t = Nat.card (Points I X) := by
  rw [Nat.card_congr (r.combineOrder e p), Nat.card_fin]

include e p in
theorem Routing.combine_input :
    let m := 2 ^ (prefixWidth a + 1)
    rows * (m+m+t) = 5 * Nat.card (Points I X) := by
  simp only [Nat.mul_add, r.rank_out e, r.combine_count e p]
  omega

end Front
