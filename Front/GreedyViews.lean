import Front.GreedyCover

namespace Front
open Finset

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]
  (E : I → Finset X)

abbrev projectionCost (i : I) (x y : X → Bool) :=
  hammingDist (fun e : E i => x e) (fun e : E i => y e)

def viewClash := closeTo (projectionCost E) (fun i => (E i).card / 4)

theorem greedy_views (xs : List (X → Bool)) (cover : ∀ x, x ∈ xs) {n b : ℕ}
    (large : ∀ i, 8 * b ≤ (E i).card) (small : n * Fintype.card I ≤ 2 ^ b) :
    let ys := xs.eraseDupsBy (viewClash E)
    n ≤ ys.length ∧
    ∀ j k : Fin ys.length, j ≠ k → ∀ i, (E i).card / 4 < projectionCost E i (ys.get j) (ys.get k) := by
  let ys := xs.eraseDupsBy (viewClash E)
  constructor
  · apply greedy_enough (projectionCost E) (fun i => (E i).card / 4)
      (fun i x => by simp [projectionCost]) xs cover _ small
    intro i y
    dsimp only [projectionCost]
    rw [focused_card (E i) y ((E i).card / 4), ← mul_assoc]
    refine (Nat.mul_le_mul_right _ (ball_volume_decay _ _ (large i))).trans ?_
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ _), Fintype.card_fun, Fintype.card_bool]
  · have sep (j k : Fin ys.length) (lt : j < k) (i : I) :
        (E i).card / 4 < projectionCost E i (ys.get k) (ys.get j) := by
      have pair : ys.Pairwise (fun a b => viewClash E b a = false) :=
        List.pairwise_eraseDupsBy xs
      have eq := List.pairwise_iff_get.mp pair j k lt
      exact Nat.lt_of_not_le (fun le => by
        have h : viewClash E (ys.get k) (ys.get j) = true := decide_eq_true ⟨i,le⟩
        rw [eq] at h
        contradiction)
    intro j k ne i
    rcases lt_or_gt_of_ne ne with h | h
    · have swap : projectionCost E i (ys.get j) (ys.get k) = projectionCost E i (ys.get k) (ys.get j) :=
        hammingDist_comm ..
      rw [swap]
      exact sep j k h i
    · exact sep k j h i

end Front
