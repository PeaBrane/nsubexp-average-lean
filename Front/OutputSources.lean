import Front.OutputData
import Front.RawGroup

namespace Front
open SumsOfProducts

private theorem split_sources {A B : Type} {m n t : ℕ}
    (e : A ≃ Fin m) (f : B ≃ Fin n) (size : m + n = t) (order : A ⊕ B ≃ Fin t)
    (eq : order = (joinedOrder e f).trans (finCongr size)) (v : Fin t → BitSource) :
    List.ofFn v = serial e (fun a ↦ v (order (.inl a))) ++
      serial f (fun b ↦ v (order (.inr b))) := by
  calc
    _ = serial order (fun z ↦ v (order z)) := by simp [serial]
    _ = _ := by rw [eq, serial_cast, serial_joined]

private theorem source_range (n : ℕ) (f : ℕ → BitSource) :
    (List.range n).map f = serial (Equiv.refl (Fin n)) (fun j ↦ f j.val) := by
  rw [← serial_coords (Equiv.refl (Fin n))]
  simp only [serial_map, Equiv.refl_apply, id_eq]

private theorem outputWord_eq {p : ℕ} (h : Fits p) (x : CoreWords p) (k : Fin (blockCount p)) :
    outputWord p (pointLabel (Equiv.refl _) (Equiv.refl _) x) k.val =
      List.ofFn (fun t : Fin (wordLen p) ↦ sourceAt h x (wordIndex h.words (.inl (k, t)))) := by
  have order : coreIndex h =
      (joinedOrder (Equiv.refl (Fin (coreLen p))) (Equiv.refl (Fin (wordLen p - coreLen p)))).trans
        (finCongr (Nat.add_sub_of_le h.room)) := by
    apply Equiv.ext
    intro t
    cases t <;> rfl
  dsimp only [outputWord]
  rw [split_sources _ _ _ (coreIndex h) order, source_range, source_range]
  apply congrArg₂ (· ++ ·)
  · apply congrArg (serial _)
    funext j
    have bit : decide (k.val * coreLen p + j.val ∈ pointLabel (Equiv.refl _) (Equiv.refl _) x) =
        decide (x k j = 1) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      exact pointLabel_mem (Equiv.refl _) (Equiv.refl _) x k j
    simp only [sourceAt, Equiv.symm_apply_apply, bit]
  · apply congrArg (serial _)
    funext j
    have place : (freeSerial p (.inl (k, j))).val = k.val * (wordLen p - coreLen p) + j.val :=
      blockOrder_index (Equiv.refl _) (Equiv.refl _) k j
    simp only [sourceAt, Equiv.symm_apply_apply, place]

theorem outputSources_eq {p : ℕ} (h : Fits p) (x : CoreWords p) :
    outputSources p (pointLabel (Equiv.refl _) (Equiv.refl _) x) = sources h x := by
  have order : wordIndex h.words =
      (joinedOrder
        (blockOrder (Equiv.refl (Fin (blockCount p))) (Equiv.refl (Fin (wordLen p))))
        (Equiv.refl (Fin (shaved p - blockCount p * wordLen p)))).trans
          (finCongr (Nat.add_sub_of_le h.words)) := by
    apply Equiv.ext
    rintro (⟨k, t⟩ | j) <;> rfl
  dsimp only [outputSources, sources]
  rw [split_sources _ _ _ (wordIndex h.words) order, serial_flat, source_range,
    ← serial_coords (Equiv.refl (Fin (blockCount p))), List.flatMap_map]
  apply congrArg₂ (· ++ ·)
  · apply congrArg (fun f : Fin (blockCount p) → List BitSource ↦
      (serial (Equiv.refl (Fin (blockCount p))) id).flatMap f)
    funext k
    exact outputWord_eq h x k
  · apply congrArg (serial _)
    funext j
    simp only [sourceAt, Equiv.symm_apply_apply]
    rfl

end Front
