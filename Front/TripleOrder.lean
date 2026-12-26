import Front.RankIO

namespace Front

variable {A B : Type} {m t : ℕ} (f : A ≃ Fin m) (g : B ≃ Fin t)

def tripleOrder : Triple A B ≃ Fin (m + m + t) :=
  (Equiv.sumCongr ((Equiv.sumCongr f f).trans finSumFinEquiv) g).trans finSumFinEquiv

theorem tripleOrder_left (s : A) :
    (tripleOrder f g (.inl (.inl s))).val = (f s).val := rfl

theorem tripleOrder_right (s : A) :
    (tripleOrder f g (.inl (.inr s))).val = m + (f s).val := rfl

theorem tripleOrder_last (s : B) :
    (tripleOrder f g (.inr s)).val = m + m + (g s).val := rfl

theorem serialSum {C : Type} (w : A ⊕ B → C) :
    serial ((Equiv.sumCongr f g).trans finSumFinEquiv) w =
      serial f (fun a ↦ w (.inl a)) ++ serial g (fun b ↦ w (.inr b)) := by
  let left : Fin m → C := fun j ↦ w (.inl (f.symm j))
  have count : (List.ofFn left).length = m := List.length_ofFn
  unfold serial
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have bound : i < m + t := by simpa only [List.length_ofFn] using hi
  by_cases h : i < (List.ofFn left).length
  · rw [List.getElem_append_left h]
    simp only [List.getElem_ofFn]
    apply congrArg w
    apply ((Equiv.sumCongr f g).trans finSumFinEquiv).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i = (f (f.symm ⟨i, by omega⟩)).val
    rw [Equiv.apply_symm_apply]
  · rw [List.getElem_append_right (Nat.le_of_not_lt h)]
    simp only [List.getElem_ofFn]
    apply congrArg w
    apply ((Equiv.sumCongr f g).trans finSumFinEquiv).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i = m + (g (g.symm ⟨i - (List.ofFn left).length, by omega⟩)).val
    rw [Equiv.apply_symm_apply]
    change i = m + (i - (List.ofFn left).length)
    omega

variable {X : Type} [DecidableEq X] (S : Finset (Finset X))

omit [DecidableEq X] in
theorem rowInputs_serial (e : Finset X ≃ Fin m) (p : ↥S ≃ Fin t) (u : Finset X → SubsetLabel) :
    rowInputs (serial e u) (serial p (fun s ↦ u s.val)) =
      serial (tripleOrder e p) (sourceLabel S u) := by
  rw [tripleOrder, serialSum, serialSum]
  simp only [rowInputs, serial, List.map_ofFn]
  rfl

end Front
