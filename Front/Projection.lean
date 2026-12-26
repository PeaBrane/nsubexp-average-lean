import Front.Focus
import Front.Ball
import Front.Packing
import Front.Orient

namespace Front

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

/-- Choose one set of orientations separated simultaneously on every prescribed
set. The same orientations are used by every pair of factors. -/
theorem simultaneous_orientations (E : I → Finset X) (n b : ℕ)
    (large : ∀ i, 8 * b ≤ (E i).card)
    (small : n * Fintype.card I ≤ 2 ^ b) :
    ∃ f : Fin n → X → Bool, ∀ j k, j ≠ k → ∀ i,
      (E i).card / 4 <
      hammingDist (fun e : E i => f j e) (fun e : E i => f k e) := by
  let cost (i : I) (x y : X → Bool) :=
    hammingDist (fun e : E i => x e) (fun e : E i => y e)
  have symm (i : I) (x y : X → Bool) : cost i x y = cost i y x := hammingDist_comm ..
  refine avoid_all n b cost symm (fun i => (E i).card / 4) ?_ small
  intro i y
  dsimp only [cost]
  rw [focused_card, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (ball_volume_decay _ _ (large i))).trans ?_
  rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ _), Fintype.card_fun, Fintype.card_bool]

theorem common_omissions (E : I → Finset X) (n b : ℕ)
    (large : ∀ i, 8 * b ≤ (E i).card)
    (small : n * Fintype.card I ≤ 2 ^ b) :
    ∃ f : Fin n → X → Bool, ∀ j k, j ≠ k → ∀ i,
      ∃ W : Finset (X × Bool), (E i).card / 4 < W.card ∧
        ∀ z ∈ W, z.1 ∈ E i ∧ z.2 = f j z.1 ∧ z.2 = !(f k z.1) := by
  obtain ⟨f, dist⟩ := simultaneous_orientations E n b large small
  refine ⟨f, fun j k hjk i => ?_⟩
  obtain ⟨W, size, both⟩ := flip_omissions (E i) (f j) (f k)
  exact ⟨W, (dist j k hjk i).trans_eq size.symm, both⟩

end Front
