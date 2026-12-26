import Front.TreeBudget
import Front.ScheduleSize

namespace Front

variable {I X J : Type} {d a l : ℕ} (r : Routing I X J d a l)

theorem Routing.tree_card :
    Fintype.card (GroupIndex d a) * (Nat.card (Routing.ChildPoints d l) * Fintype.card ↥r.sels) =
      Nat.card (Points I X) := by
  rw [← Nat.card_congr r.assemble]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]
  rw [Nat.mul_assoc, Nat.mul_comm (Fintype.card ↥r.sels)]

include r in
private theorem child_selector_bound :
    Nat.card (Routing.ChildPoints d l) * 2 ^ prefixWidth a ≤ Nat.card (Points I X) := by
  rw [← r.tree_card, r.selCount]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

include r in
theorem Routing.child_le : Nat.card (Routing.ChildPoints d l) ≤ Nat.card (Points I X) :=
  (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (child_selector_bound r)

include r in
theorem Routing.prefix_le {D : ℕ} (small : Nat.card (Points I X) ≤ 2^D) : prefixWidth a ≤ D := by
  have pos : 0 < Nat.card (Routing.ChildPoints d l) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_mul_of_pos_left _ pos).trans ((child_selector_bound r).trans small)

end Front
