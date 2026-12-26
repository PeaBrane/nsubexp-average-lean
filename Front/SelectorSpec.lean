import Front.MaskSpec
import Front.SelectorTest
import Front.SelectorPrefix

namespace Front
open Finset

def selectorLabel (a : ℕ) :=
  labelSet (fun i => (slotIndex a i).val) (serial (slotIndex a) id)

/-- The actual ordered prefix of the filtered list provides all the selectors. -/
theorem buildSelectors_spec (a N : ℕ) (big : 2 ^ (prefixWidth a + 1) ≤ N)
    (W : Fin (2^a) → Finset (Slots a)) (labels : Fin (2^a) → SubsetLabel)
    (hl : ∀ i s, (slotIndex a s).val ∈ labels i ↔ s ∈ W i)
    (hW : ∀ i j, i ≠ j → 16*(a+1) ≤ (W j \ W i).card) :
    ∃ (S : Finset (Finset (Slots a))) (p : ↥S ≃ Fin (2 ^ prefixWidth a)),
      (∀ C ∈ S, SelectorAdmissible W C) ∧
      buildSelectors a (List.range N) (List.ofFn labels) =
        serial p (fun s => selectorLabel a s.val) := by
  have dim : Fintype.card (Slots a) = 128 * (a + 1) := by
    simp only [Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨T, large, good⟩ := exists_admissible_selectors W (k := 16 * (a+1))
    (by omega) (by change 16 * (a+1) ≤ Fintype.card (Slots a); omega) hW
    (by simpa only [Fintype.card_fin] using selector_bound a)
  rw [dim] at large
  obtain ⟨e, he⟩ := subsetTable_serial (slotIndex a) (serial (slotIndex a) id)
    (serial_length _ _) N big
  rw [slotIndex_order] at he
  have hc : Function.Injective (fun i => (slotIndex a i).val) :=
    Fin.val_injective.comp (slotIndex a).injective
  have sep (i j) (ne : i ≠ j) : ∃ x, x ∈ W j ∧ x ∉ W i := by
    obtain ⟨x,h⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (hW i j ne))
    exact ⟨x, mem_sdiff.mp h⟩
  unfold buildSelectors validSelectors
  rw [he]
  exact pick_serial e (selectorLabel a) (labelSet_injective _ _ hc (serial_onto _))
    _ (SelectorAdmissible W) (testSelector_eq _ _ hc (serial_onto _) W labels hl sep) T large good

end Front
