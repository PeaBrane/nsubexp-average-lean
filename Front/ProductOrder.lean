import Front.CoreTemplate

namespace Front

section

variable {X Y : Type} {m n : ℕ} (a : X ≃ Fin m) (b : Y ≃ Fin n)

/-- Enumerate pairs with the second coordinate changing fastest. -/
def productOrder : Fin (m * n) ≃ X × Y :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr a.symm b.symm)

theorem productOrder_fst (i : Fin (m * n)) :
    (a (productOrder a b i).1).val = i.val / n :=
  congrArg Fin.val (a.apply_symm_apply i.divNat)

theorem productOrder_snd (i : Fin (m * n)) :
    (b (productOrder a b i).2).val = i.val % n :=
  congrArg Fin.val (b.apply_symm_apply i.modNat)

end

theorem ofFn_map_range {X : Type} {n : ℕ} (f : Fin n → X) (g : ℕ → X)
    (hg : ∀ i : Fin n, g i.val = f i) : (List.range n).map g = List.ofFn f := by
  refine List.ext_getElem (by simp) fun i _ hi ↦ ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact hg ⟨i, by simpa using hi⟩

end Front
