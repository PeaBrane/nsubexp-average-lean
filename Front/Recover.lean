import Front.PairRank
import Front.CodePacking
import Front.Masks
import Front.Volume
import Front.Selectors

namespace Front
open Finset

abbrev Slots (a : ℕ) := Fin (64 * (a + 1)) × Bool

/-- A single family of masks works for all ring-valued factor tables.
At least half of the subsets are available to index the paired outputs. -/
theorem many_selectors (a : ℕ) :
    ∃ (W : Fin (2 ^ a) → Finset (Slots a)) (S : Finset (Finset (Slots a))),
      2 ^ (128 * (a + 1) - 1) ≤ S.card ∧ ∀ C ∈ S, SelectorAdmissible W C := by
  obtain ⟨W, hW⟩ := exists_masks_of_hamming a (code_packing a (ballVolume_quarter a))
  have dim : Fintype.card (Slots a) = 128 * (a + 1) := by
    simp only [Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨S, large, good⟩ := exists_admissible_selectors W (k := 16 * (a+1))
    (by omega) (by change 16 * (a+1) ≤ Fintype.card (Slots a); omega) hW
    (by simpa only [Fintype.card_fin] using selector_bound a)
  exact ⟨W, S, by rw [← dim]; exact large, good⟩

theorem paired_identity (a : ℕ) :
    ∃ (W : Fin (2 ^ a) → Finset (Slots a)) (S : Finset (Finset (Slots a))),
      2 ^ (128 * (a + 1) - 1) ≤ S.card ∧
      ∀ (R : Type) [CommRing R] (F G : Finset (Slots a) → Fin (2 ^ a) → R), ∀ C ∈ S,
        (∑ T ∈ C.powerset, (-1 : R) ^ (C.card - T.card) *
          ∑ i ∈ range (C.card + 1), rankedZeta (pairLeft S W F) i T *
            rankedZeta (pairRight S W G) (C.card - i) T) -
          pairCorrection S W F G C = ∑ i, F C i * G C i := by
  obtain ⟨W, S, hS, good⟩ := many_selectors a
  exact ⟨W, S, hS, fun _ _ F G C hC => recover_diagonal S W F G C (good C hC) hC⟩

end Front
