import Front.Node
import Front.WordData

namespace Front
open SumsOfProducts

/-- The initial presentation omits every coordinate of the designated word. -/
theorem WordData.initial {K L M N : ℕ} {f : (Fin K → Fin L → 𝔽₂) → ZMod M}
    (h : WordData N f) : Presented (Fin N) L f := by
  obtain ⟨g, eq⟩ := h
  refine ⟨fun j i z ↦ g j i (fun t ↦ z t.val), ?_, eq⟩
  intro j
  refine ⟨Finset.univ, by simp, ?_⟩
  intro i x y hxy
  apply congrArg (g j i)
  funext t a
  exact hxy t.val a (Or.inl t.property)

/-- Relabeling words, coordinates, and summands preserves the omission bound. -/
theorem Presented.relabel {I X J I' X' J' R : Type} [Fintype I] [Fintype J]
    [Fintype I'] [Fintype J'] [CommRing R] {s : ℕ} {f : Points I X → R}
    (h : Presented J s f) (e : I ≃ I') (d : X ≃ X') (k : J ≃ J') :
    Presented J' s (fun z : Points I' X' ↦ f (fun i x ↦ z (e i) (d x))) := by
  obtain ⟨g, hg, eq⟩ := h
  let back (z : Points I' X') : Points I X := fun i x ↦ z (e i) (d x)
  refine ⟨fun j i z ↦ g (k.symm j) (e.symm i) (back z), ?_, ?_⟩
  · intro j
    obtain ⟨U, hU, hOmit⟩ := hg (k.symm j)
    refine ⟨U.map d.toEmbedding, by simpa only [Finset.card_map] using hU, ?_⟩
    intro i x y hxy
    apply hOmit (e.symm i) (back x) (back y)
    intro l a hla
    apply hxy (e l) (d a)
    rcases hla with hl | ha
    · left
      intro he
      exact hl (e.injective (he.trans (e.apply_symm_apply i).symm))
    · right
      intro hd
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hd
      have same : b = a := d.injective hba
      exact ha (same ▸ hb)
  · intro z
    refine (eq (back z)).trans ?_
    refine Fintype.sum_equiv k _ _ fun j ↦ Fintype.prod_equiv e _ _ fun i ↦ ?_
    simp only [Equiv.symm_apply_apply]

end Front
