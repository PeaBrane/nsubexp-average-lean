import Front.Projection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy

namespace Front
open Finset

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]

def closeTo (cost : I → X → X → ℕ) (r : I → ℕ) (x y : X) : Bool :=
  decide (∃ i, cost i x y ≤ r i)

/-- A single greedy scan suffices. The rejected entries lie in the union
of the balls around the retained entries. -/
theorem greedy_enough (cost : I → X → X → ℕ) (r : I → ℕ)
    (zero : ∀ i x, cost i x x = 0)
    (xs : List X) (cover : ∀ x, x ∈ xs) {n b : ℕ}
    (volume : ∀ i y, 2 ^ b * (univ.filter fun x ↦ cost i x y ≤ r i).card ≤ Fintype.card X)
    (small : n * Fintype.card I ≤ 2 ^ b) :
    n ≤ (xs.eraseDupsBy (closeTo cost r)).length := by
  classical
  let ys := xs.eraseDupsBy (closeTo cost r)
  let ball (p : Fin ys.length × I) := univ.filter fun x => cost p.2 x (ys.get p.1) ≤ r p.2
  have full : univ ⊆ univ.biUnion ball := by
    intro x _
    obtain ⟨y,hy,h⟩ := List.exists_mem_eraseDupsBy (r := closeTo cost r) (cover x)
    have near : ∃ i, cost i x y ≤ r i := by
      rcases h with rfl | h
      · obtain ⟨i⟩ := ‹Nonempty I›
        exact ⟨i, by rw [zero]; exact Nat.zero_le _⟩
      · exact of_decide_eq_true h
    obtain ⟨i,hi⟩ := near
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (show y ∈ ys from hy)
    exact mem_biUnion.mpr ⟨(⟨j,hj⟩,i),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  by_contra! h
  have room := (Nat.mul_lt_mul_of_pos_right h (Fintype.card_pos (α := I))).trans_le small
  have impossible : 2 ^ b * Fintype.card X < 2 ^ b * Fintype.card X := by
    calc
      _ ≤ 2 ^ b * (univ.biUnion ball).card := by
        rw [← Finset.card_univ]
        exact Nat.mul_le_mul_left _ (card_le_card full)
      _ ≤ 2 ^ b * (∑ p, (ball p).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p, 2 ^ b * (ball p).card := Finset.mul_sum _ _ _
      _ ≤ (univ : Finset (Fin ys.length × I)).card * Fintype.card X :=
        sum_le_card_nsmul _ _ _ fun p _ => volume p.2 (ys.get p.1)
      _ = ys.length * Fintype.card I * Fintype.card X := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fin]
      _ < _ := Nat.mul_lt_mul_of_pos_right room Fintype.card_pos
  exact (Nat.lt_irrefl _) impossible

end Front
