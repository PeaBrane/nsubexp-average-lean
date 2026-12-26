import SumsOfProducts.NormalForm

/-! Restricting the normal form to an encoding that hides the designated blocks. -/

namespace SumsOfProducts

/-- Reindex the transcripts by a finite ordinal. Restriction preserves disjointness and
makes each factor independent of its assigned block. -/
theorem restrict_products {n N K σ : ℕ} {B : Fin K → Set (Fin n)} {f : BoolFun (Fin n)}
    {V : Fin K → (Fin N → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)}
    {E : (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin N → 𝔽₂)}
    (hV : ∀ a, DependsOn (fun x ↦ V a (E x)) (B a)ᶜ)
    (χ : (Fin (K ^ 2) → 𝔽₂) → Fin K → BoolFun (Fin σ ⊕ Fin 0))
    (hχ : ∀ x,
      let product μ := ∏ a, χ μ a (Sum.elim (V a (E x)) (0 : Fin 0 → 𝔽₂))
      f x = ∑ μ, product μ ∧ ∀ μ μ', product μ = 1 → product μ' = 1 → μ = μ') :
    IsDisjointSumOnBlocks B ((K ^ 2 : ℕ) : ℝ) f := by
  let e := (Fintype.equivFin (Fin (K ^ 2) → 𝔽₂)).symm
  let h (μ : Fin (K ^ 2) → 𝔽₂) (a : Fin K) (x : Fin n → 𝔽₂) :=
    χ μ a (Sum.elim (V a (E x)) (0 : Fin 0 → 𝔽₂))
  refine ⟨Fintype.card (Fin (K ^ 2) → 𝔽₂), fun j ↦ h (e j), ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_natCast, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    simp
  · intro j a x y hxy
    have hv : V a (E x) = V a (E y) := @hV a x y hxy
    exact congrArg (fun w ↦ χ (e j) a (Sum.elim w (0 : Fin 0 → 𝔽₂))) hv
  · intro x
    exact (hχ x).1.trans (e.sum_comp (fun μ ↦ ∏ a, h μ a x)).symm
  · intro x j j' hj hj'
    exact e.injective ((hχ x).2 (e j) (e j') hj hj')

end SumsOfProducts
