import Front.Recover
import Front.Bounds

namespace Front

theorem exact_selectors (a : ℕ) :
    ∃ (W : Fin (2 ^ a) → Finset (Slots a)) (S : Finset (Finset (Slots a))),
      S.card = 2 ^ prefixWidth a ∧ ∀ C ∈ S, SelectorAdmissible W C := by
  obtain ⟨W, S, large, good⟩ := many_selectors a
  obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq large
  exact ⟨W, T, size, fun C hC ↦ good C (sub hC)⟩

theorem selector_ord {a : ℕ} {S : Finset (Finset (Slots a))} (h : S.card = 2 ^ prefixWidth a) :
    Nonempty (↥S ≃ (Fin (prefixWidth a) → ZMod 2)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card, h]

end Front
