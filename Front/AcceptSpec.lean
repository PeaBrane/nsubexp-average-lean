import Front.BranchLookup

namespace Front

private theorem selector_injective (a : ℕ) : Function.Injective (selectorLabel a) :=
  labelSet_injective (fun i => (slotIndex a i).val) (serial (slotIndex a) id)
    (Fin.val_injective.comp (slotIndex a).injective) (serial_onto (slotIndex a))

private theorem maskPart_selector {a : ℕ} (mask : SubsetLabel) (W : Finset (Slots a))
    (ok : ∀ i, (slotIndex a i).val ∈ mask ↔ i ∈ W) (b : Bool) (C : Finset (Slots a)) :
    maskPart b mask (selectorLabel a C) = selectorLabel a (sideKey b C W) := by
  unfold maskPart selectorLabel labelSet
  rw [List.filter_map, List.filter_filter]
  apply congrArg (List.map _)
  apply congrArg (fun pred => (serial (slotIndex a) id).filter pred)
  funext i
  have test : decide ((slotIndex a i).val ∈ mask) = decide (i ∈ W) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using ok i
  cases b <;> by_cases hc : i ∈ C <;> by_cases hw : i ∈ W <;>
    simp [Function.comp_apply, sideKey, test, hc, hw]

theorem sideAccept_spec {a : ℕ} (mask : SubsetLabel) (W : Finset (Slots a))
    (ok : ∀ i, (slotIndex a i).val ∈ mask ↔ i ∈ W) (b : Bool) (C T : Finset (Slots a)) :
    sideAccept b mask (selectorLabel a C) (selectorLabel a T) = true ↔ sideKey b C W = T := by
  rw [sideAccept, decide_eq_true_eq, maskPart_selector mask W ok, (selector_injective a).eq_iff]

theorem jointAccept_spec {a : ℕ} (mask : SubsetLabel) (W : Finset (Slots a))
    (ok : ∀ i, (slotIndex a i).val ∈ mask ↔ i ∈ W) (L R T : Finset (Slots a)) :
    jointAccept mask (selectorLabel a L) (selectorLabel a R) (selectorLabel a T) = true ↔
      (L ∩ W = T ∩ W ∧ R \ W = T \ W) ∧ L ≠ R := by
  simp only [jointAccept, Bool.and_eq_true, decide_eq_true_eq, maskPart_selector mask W ok,
    Ne, (selector_injective a).eq_iff] <;> rfl

end Front
