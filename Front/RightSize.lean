import Front.Node
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card

namespace Front

/-- Removing the prefix loses at most one omitted coordinate per prefix position. -/
theorem trim_suffix {X P J : Type} [Fintype P] [DecidableEq X] {s : ℕ}
    (U : J → Finset (P ⊕ X)) (hU : ∀ j, s ≤ (U j).card) :
    ∃ E : J → Finset X, ∀ j, s - Fintype.card P ≤ (E j).card ∧
      ∀ e ∈ E j, Sum.inr e ∈ U j := by
  refine ⟨fun j ↦ (U j).toRight, fun j ↦ ⟨?_, fun _ h ↦ Finset.mem_toRight.mp h⟩⟩
  change s - Fintype.card P ≤ (U j).toRight.card
  have hsum := Finset.card_toLeft_add_card_toRight (u := U j)
  have hleft := Finset.card_le_univ (U j).toLeft
  have hsize := hU j
  omega

/-- Selecting one Boolean tag for each suffix coordinate preserves cardinality. -/
theorem tag_suffix {X : Type} [DecidableEq X] (E : Finset X) (u : X → Bool) :
    ∃ V : Finset (X × Bool), V.card = E.card ∧ ∀ z ∈ V, z.1 ∈ E ∧ z.2 = u z.1 := by
  refine ⟨E.image (fun x ↦ (x, u x)), ?_, ?_⟩
  · apply Finset.card_image_of_injective
    intro x y h
    exact congrArg Prod.fst h
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hx, rfl⟩

end Front
