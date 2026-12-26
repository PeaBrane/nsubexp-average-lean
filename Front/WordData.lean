import Front.GateRank

namespace Front
open SumsOfProducts

/-- Each factor receives the words at all positions except its own. -/
def WordData {K L M : ℕ} (N : ℕ) (F : (Fin K → Fin L → 𝔽₂) → ZMod M) : Prop :=
  ∃ g : Fin N → (i : Fin K) → ({j : Fin K // j ≠ i} → Fin L → 𝔽₂) → ZMod M,
    ∀ z, F z = ∑ j, ∏ i, g j i (fun t ↦ z t.val)

theorem word_data {K L N M : ℕ} {F : (Fin K → Fin L → 𝔽₂) → ZMod M}
    (g : Fin N → Fin K → (Fin K → Fin L → 𝔽₂) → ZMod M)
    (hg : ∀ j i (x y : Fin K → Fin L → 𝔽₂), (∀ t, t ≠ i → x t = y t) → g j i x = g j i y)
    (eq : ∀ z, F z = ∑ j, ∏ i, g j i z) : WordData N F := by
  let fill (i : Fin K) (u : {j : Fin K // j ≠ i} → Fin L → 𝔽₂) : Fin K → Fin L → 𝔽₂ :=
    fun t ↦ if ht : t ≠ i then u ⟨t, ht⟩ else 0
  refine ⟨fun j i u ↦ g j i (fill i u), fun z ↦ ?_⟩
  rw [eq z]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  apply hg j i
  intro t ht
  simp only [fill, dif_pos ht]

end Front
