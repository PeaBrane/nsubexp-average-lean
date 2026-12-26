import Front.Projection

namespace Front

open Finset

theorem select_views {E X J : Type} [DecidableEq E] [Fintype J] [DecidableEq X] [Fintype X]
    (S : Finset (Finset E)) (L : J → Finset X) {b : ℕ} (large : ∀ j, 8 * b ≤ (L j).card)
    (small : S.card * Fintype.card J ≤ 2 ^ b) :
    ∃ u : Finset E → X → Bool, ∀ C D, C ∈ S → D ∈ S → C ≠ D → ∀ j,
      ∃ V : Finset (X × Bool), (L j).card / 4 < V.card ∧
        ∀ z ∈ V, z.1 ∈ L j ∧ z.2 = u C z.1 ∧ z.2 = !(u D z.1) := by
  obtain ⟨f, hf⟩ := common_omissions L (Fintype.card ↥S) b large
    (by simpa only [Fintype.card_coe] using small)
  let e := Fintype.equivFin ↥S
  let u (C : Finset E) : X → Bool := if h : C ∈ S then f (e ⟨C, h⟩) else fun _ ↦ false
  refine ⟨u, ?_⟩
  intro C D hC hD hne j
  have diff : e ⟨C, hC⟩ ≠ e ⟨D, hD⟩ := fun h ↦ hne (congrArg Subtype.val (e.injective h))
  simpa only [u, dif_pos hC, dif_pos hD] using hf _ _ diff j

end Front
