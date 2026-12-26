import SumsOfProducts.Formulas

/-! # Substituting affine inputs into a layered computation -/

namespace SumsOfProducts

set_option autoImplicit false

/-- Substitution by affine functions preserves every layer bound. -/
theorem IsLayered.preaffine {X Y : Type} {r B K : ℕ} {f : BoolFun X} (h : IsLayered r B K f)
    (A : (Y → 𝔽₂) → (X → 𝔽₂)) (hA : ∀ i, (fun x ↦ A x i) ∈ affine (inputBits Y)) :
    IsLayered r B K (fun x ↦ f (A x)) := by
  classical
  let pull : BoolFun X →ₗ[𝔽₂] BoolFun Y := LinearMap.funLeft 𝔽₂ 𝔽₂ A
  have onAffine {S : Set (BoolFun X)} {S' : Set (BoolFun Y)}
      (maps : ∀ g ∈ S, pull g ∈ affine S') : affine S ≤ (affine S').comap pull :=
    affine_le.2 ⟨one_mem_affine (S := S'), fun g hg ↦ maps g hg⟩
  obtain ⟨S, layers, output⟩ := h
  suffices ∃ S' : Set (BoolFun Y), HasLayers B K r S' ∧ ∀ g ∈ S, pull g ∈ affine S' from
    this.imp fun _ hs ↦ ⟨hs.1, onAffine hs.2 output⟩
  clear output
  induction layers with
  | inputs =>
    refine ⟨_, .inputs, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hA i
  | layer top _ few areGates ih =>
    obtain ⟨S', layers, maps⟩ := ih
    refine ⟨_, layers.layer (top.image pull) (Finset.card_image_le.trans few) ?_, ?_⟩
    · intro g hg
      obtain ⟨g, onTop, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨φ, arg, isAffine, eq⟩ := areGates g onTop
      exact ⟨φ, fun k ↦ pull (arg k), fun k ↦ onAffine maps (isAffine k), fun _ ↦ eq _⟩
    · intro g hg
      rcases hg with old | newGate
      · exact affine_mono Set.subset_union_left (maps g old)
      · exact subset_affine (Or.inr (Finset.mem_image_of_mem pull newGate))

/-- A linear functional on the first group of coordinates is an affine input. -/
theorem linear_inl_mem_affine {Y Z : Type} [Fintype Y] (l : (Y → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) :
    (fun x : Y ⊕ Z → 𝔽₂ ↦ l (x ∘ Sum.inl)) ∈ affine (inputBits (Y ⊕ Z)) := by
  classical
  have expand : (fun x : Y ⊕ Z → 𝔽₂ ↦ l (x ∘ Sum.inl)) =
      ∑ j : Y, (l fun k ↦ if j = k then 1 else 0) • (fun x : Y ⊕ Z → 𝔽₂ ↦ x (.inl j)) := by
    funext x
    simp [LinearMap.pi_apply_eq_sum_univ l (x ∘ Sum.inl), mul_comm]
  rw [expand]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (subset_affine ⟨.inl j, rfl⟩)

/-- Lift a layered function along a linear decoder with no public variables. -/
theorem IsLayered.prelinear {n N r B K : ℕ} {f : BoolFun (Fin n)} (h : IsLayered r B K f)
    (D : (Fin N → 𝔽₂) →ₗ[𝔽₂] (Fin n → 𝔽₂)) :
    IsLayered r B K (fun x : Fin N ⊕ Fin 0 → 𝔽₂ ↦ f (D (x ∘ Sum.inl))) :=
  h.preaffine (fun x : Fin N ⊕ Fin 0 → 𝔽₂ ↦ D (x ∘ Sum.inl))
    fun i ↦ linear_inl_mem_affine (Z := Fin 0) ((LinearMap.proj i).comp D)

end SumsOfProducts
