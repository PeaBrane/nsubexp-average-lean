import Front.Node

namespace Front

variable {I X J K Y R : Type}

/-- Relabel words by `e` and the coordinates within each word by `v`. -/
def changePoint (e : I ≃ K) (v : X ≃ Y) : Points K Y ≃ Points I X where
  toFun z i x := z (e i) (v x)
  invFun z k y := z (e.symm k) (v.symm y)
  left_inv z := by
    funext k y
    simp only [Equiv.apply_symm_apply]
  right_inv z := by
    funext i x
    simp only [Equiv.symm_apply_apply]

def mapOmissions (v : X ≃ Y) (U : J → Finset X) (j : J) : Finset Y :=
  (U j).map v.toEmbedding

def mapFactors (e : I ≃ K) (v : X ≃ Y) (g : J → I → Points I X → R)
    (j : J) (k : K) (z : Points K Y) : R :=
  g j (e.symm k) (changePoint e v z)

theorem mapFactors_omits (e : I ≃ K) (v : X ≃ Y) (U : J → Finset X)
    (g : J → I → Points I X → R) (hidden : ∀ j i, Omits i (U j) (g j i)) :
    ∀ j k, Omits k (mapOmissions v U j) (mapFactors e v g j k) := by
  intro j k x y hxy
  apply hidden j (e.symm k) (changePoint e v x) (changePoint e v y)
  intro i a hia
  apply hxy (e i) (v a)
  rcases hia with hi | ha
  · left
    intro he
    exact hi (e.injective (he.trans (e.apply_symm_apply k).symm))
  · right
    intro hm
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hm
    have eq : b = a := v.injective hba
    exact ha (eq ▸ hb)

theorem mapFactors_sum [Fintype J] [Fintype I] [Fintype K] [CommRing R]
    (e : I ≃ K) (v : X ≃ Y) (g : J → I → Points I X → R) (z : Points K Y) :
    (∑ j, ∏ k, mapFactors e v g j k z) = ∑ j, ∏ i, g j i (changePoint e v z) := by
  refine Finset.sum_congr rfl ?_
  intro j _
  exact Fintype.prod_equiv e.symm _ _ (fun _ ↦ rfl)

end Front
