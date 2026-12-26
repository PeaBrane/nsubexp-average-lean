import Front.ExactSelectors

namespace Front

theorem masks_for {J : Type} [Fintype J] {a : ℕ} (hj : Fintype.card J = 2 ^ a) :
    ∃ (W : J → Finset (Slots a)) (S : Finset (Finset (Slots a))),
      S.card = 2 ^ prefixWidth a ∧ ∀ C ∈ S, SelectorAdmissible W C := by
  obtain ⟨W, S, size, good⟩ := exact_selectors a
  let e := Fintype.equivFinOfCardEq hj
  refine ⟨W ∘ e, S, size, ?_⟩
  intro C hC i j hij
  exact good C hC (e i) (e j) (fun he ↦ hij (e.injective he))

theorem mask_count (a : ℕ) : Fintype.card (Finset (Slots a)) = 2 * 2 ^ prefixWidth a := by
  have dim : Fintype.card (Slots a) = prefixWidth a + 1 := by
    simp only [Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, prefixWidth]
    omega
  rw [Fintype.card_finset, dim, pow_succ, mul_comm]

end Front
