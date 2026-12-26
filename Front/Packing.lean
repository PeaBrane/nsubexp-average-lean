import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

/-! Simultaneous separation for the two word families in Kintali, Lemma 5.1. -/

namespace Front

open Finset

/-- Each earlier word forbids one ball per cost, each covering at most a fraction 2⁻ᵇ. -/
theorem avoid_all {X I : Type} [Fintype X] [Nonempty X] [Fintype I] (n b : ℕ)
    (cost : I → X → X → ℕ) (symm : ∀ i x y, cost i x y = cost i y x) (r : I → ℕ)
    (h : ∀ i y, 2 ^ b * (univ.filter fun x ↦ cost i x y ≤ r i).card ≤ Fintype.card X)
    (small : n * Fintype.card I ≤ 2 ^ b) :
    ∃ f : Fin n → X, ∀ j k, j ≠ k → ∀ i, r i < cost i (f j) (f k) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
  | succ n ih =>
    have room : n * Fintype.card I < 2 ^ b := by
      obtain hzero | hpos := Nat.eq_zero_or_pos (Fintype.card I)
      · rw [hzero, mul_zero]
        exact Nat.two_pow_pos b
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hpos).trans_le small
    obtain ⟨f, hf⟩ := ih room.le
    let ball (p : Fin n × I) := univ.filter fun x ↦ cost p.2 x (f p.1) ≤ r p.2
    let bad := univ.biUnion ball
    have few : 2 ^ b * bad.card < 2 ^ b * Fintype.card X := by
      calc
        2 ^ b * bad.card ≤ 2 ^ b * (∑ p, (ball p).card) :=
          Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p, 2 ^ b * (ball p).card := Finset.mul_sum _ _ _
        _ ≤ (univ : Finset (Fin n × I)).card * Fintype.card X :=
          sum_le_card_nsmul _ _ _ fun p _ ↦ h p.2 (f p.1)
        _ = n * Fintype.card I * Fintype.card X := by
          rw [card_univ, Fintype.card_prod, Fintype.card_fin]
        _ < _ := Nat.mul_lt_mul_of_pos_right room Fintype.card_pos
    have free : bad.card < (univ : Finset X).card := by
      rw [card_univ]
      exact Nat.lt_of_mul_lt_mul_left few
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card free
    have far (j : Fin n) (i : I) : r i < cost i x (f j) :=
      not_le.mp fun e ↦ hx (mem_biUnion.mpr ⟨(j, i), mem_univ _, mem_filter.mpr ⟨mem_univ _, e⟩⟩)
    refine ⟨Fin.cons x f, Fin.forall_fin_succ.mpr ⟨?_, fun j ↦ ?_⟩⟩
    · refine Fin.forall_fin_succ.mpr ⟨fun e ↦ (e rfl).elim, ?_⟩
      intro k _ i
      rw [Fin.cons_zero, Fin.cons_succ]
      exact far k i
    · refine Fin.forall_fin_succ.mpr ⟨?_, fun k ↦ ?_⟩
      · intro _ i
        rw [Fin.cons_succ, Fin.cons_zero, symm]
        exact far j i
      · intro hjk i
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hf j k (fun e ↦ hjk (congrArg Fin.succ e)) i

end Front
