import Front.ScheduleSize

namespace Front

theorem slot_count (a : ℕ) : Fintype.card (Slots a) = prefixWidth a + 1 := by
  simp only [Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, prefixWidth]
  omega

variable {I X J : Type} {d a l : ℕ} (r : Routing I X J d a l)

theorem Routing.order_length : r.order.length = prefixWidth a + 1 := by
  have allSlots : r.order.toFinset = Finset.univ := by
    ext t
    simp [r.cover t]
  rw [← List.toFinset_card_of_nodup r.once, allSlots, Finset.card_univ, slot_count]

include r in
theorem Routing.rank_out {rows : ℕ}
    (e : GroupIndex d a × Routing.ChildPoints d l ≃ Fin rows) :
    rows * 2 ^ (prefixWidth a + 1) = 2 * Nat.card (Points I X) := by
  have count := Fintype.card_congr e.symm
  rw [Fintype.card_fin, Fintype.card_prod] at count
  rw [count, ← Nat.card_congr r.assemble, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, r.selCount, pow_succ]
  ring

include r in
theorem Routing.rank_width {rows : ℕ}
    (e : GroupIndex d a × Routing.ChildPoints d l ≃ Fin rows) :
    rows * (6 * 2 ^ (prefixWidth a + 1)) = 12 * Nat.card (Points I X) := by
  calc
    _ = 6 * (rows * 2 ^ (prefixWidth a + 1)) := by ring
    _ = _ := by rw [r.rank_out e]; ring

end Front
