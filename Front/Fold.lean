import Front.GateRank

namespace Front

open SumsOfProducts

variable {p q K N : ℕ} {B : Fin K → Set (Fin p)} {D : Fin K → Set (Fin (p - q))}

/-- Summing over the last `q` bits uses one copy of the expansion per assignment. -/
theorem fold_rank {f : (Fin p → 𝔽₂) → ℤ} (hf : Few B N f)
    (e : (Fin p → 𝔽₂) ≃ ((Fin (p - q) → 𝔽₂) × (Fin q → 𝔽₂)))
    (ha : ∀ (u : Fin q → 𝔽₂) (i : Fin K) (x y : Fin (p - q) → 𝔽₂),
      (∀ j ∈ (D i)ᶜ, x j = y j) → ∀ j ∈ (B i)ᶜ, e.symm (x, u) j = e.symm (y, u) j) :
    Few D (2 ^ q * N) (fun x ↦ ∑ u, f (e.symm (x, u))) := by
  obtain ⟨j, hj, g, hg, eq⟩ := hf
  refine ⟨Fintype.card ((Fin q → 𝔽₂) × Fin j), ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.mul_le_mul_left _ hj
  refine Factored.of_family (Fintype.equivFin ((Fin q → 𝔽₂) × Fin j)).symm
    (fun t i x ↦ g t.2 i (e.symm (x, t.1))) ?_ ?_
  · intro t i x y hxy
    exact @hg t.2 i (e.symm (x, t.1)) (e.symm (y, t.1)) (ha t.1 i x y hxy)
  · intro x
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦ eq (e.symm (x, u))

end Front
