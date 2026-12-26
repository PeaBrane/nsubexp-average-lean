import Shared.Algebra.Codes.Volume

namespace Front

open Finset

/-- A Hamming ball on the coordinates in `S` permits arbitrary bits on the complement. -/
theorem focused_card {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (y : X → Bool)
    (r : ℕ) :
    (univ.filter fun x : X → Bool ↦
      hammingDist (fun i : S ↦ x i) (fun i : S ↦ y i) ≤ r).card =
      Code.ballVolume 2 S.card r * 2 ^ (Fintype.card X - S.card) := by
  let A := univ.filter fun u : S → Bool ↦ hammingDist u (fun i : S ↦ y i) ≤ r
  let B := (univ : Finset ({i : X // i ∉ S} → Bool))
  have hc : Fintype.card {i : X // i ∉ S} = Fintype.card X - S.card := by
    rw [Fintype.card_of_subtype (p := fun i ↦ i ∉ S) Sᶜ (by simp), card_compl]
  calc
    _ = (A ×ˢ B).card := by
      apply card_equiv (Equiv.piEquivPiSubtypeProd (fun i : X ↦ i ∈ S) (fun _ ↦ Bool))
      intro x
      simp only [A, B, mem_product, mem_filter, mem_univ, true_and, and_true] <;> rfl
    _ = _ := by
      dsimp only [A, B]
      rw [card_product, Code.card_ball, Fintype.card_coe, card_univ, Fintype.card_fun,
        Fintype.card_bool, hc]

end Front
