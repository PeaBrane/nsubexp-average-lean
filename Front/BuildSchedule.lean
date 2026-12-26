import Front.RouteExist

namespace Front
open Finset

theorem schedule_exists (d : ℕ) {I X J : Type} [Fintype I] [Fintype X] [Fintype J]
    (U : J → Finset X) {a s : ℕ} (hi : Fintype.card I = 2^d) (hj : Fintype.card J = 2^a)
    (ha : 1 ≤ a) (hu : ∀ j, s ≤ (U j).card) (room : 2^14 * (2^d)^11 * a ≤ s) :
    Nonempty (Schedule d I X J U) := by
  induction d generalizing I X J a s with
  | zero =>
    rw [pow_zero] at hi
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hi
    have low : a ≤ s := by norm_num at room; omega
    exact ⟨.leaf i hi univ.toList (nodup_toList _) (fun _ => by simp)
      a (by rw [Nat.card_eq_fintype_card, hj]) (fun j => low.trans (hu j))⟩
  | succ d ih =>
    have t : 1 ≤ 2^d := Nat.one_le_two_pow
    rw [pow_succ' (2 : ℕ) d] at room
    obtain ⟨big, next⟩ := descend_omissions _ _ _ t ha room
    obtain ⟨l,r,sz,side,joint⟩ := Routing.supply U hi hj hu big
    have labels : Fintype.card ↥r.sels = 2 ^ prefixWidth a :=
      (Fintype.card_coe _).trans sz
    have first : Fintype.card (J × ↥r.sels) = 2 ^ (a + prefixWidth a) := by
      rw [Fintype.card_prod, hj, labels, pow_add]
    have last : Fintype.card (J × ↥r.sels × ↥r.sels) = 2 ^ (a + 2 * prefixWidth a) := by
      rw [Fintype.card_prod, Fintype.card_prod, hj, labels, two_mul, pow_add, pow_add]
    have sm := (Nat.mul_le_mul_left (2^14 * (2^d)^11)
      (show a + prefixWidth a ≤ a + 2 * prefixWidth a by omega)).trans next
    obtain ⟨left⟩ := ih (r.sideSets U false) (Fintype.card_fin _) first
      (by omega) (side false) sm
    obtain ⟨right⟩ := ih (r.sideSets U true) (Fintype.card_fin _) first
      (by omega) (side true) sm
    obtain ⟨diag⟩ := ih (r.jointSets U) (Fintype.card_fin _) last (by omega) joint next
    exact ⟨.fork r left right diag⟩

end Front
