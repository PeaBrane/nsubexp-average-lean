import SumsOfProducts.Definitions

/-! Realizing prescribed missing blocks for a family of common linear views. -/

namespace SumsOfProducts

open Module Submodule

theorem independent_choice {n N : ℕ}
    (U : Fin n → Submodule 𝔽₂ (Fin N → 𝔽₂)) (hu : ∀ j, n ≤ finrank 𝔽₂ (U j)) :
    ∃ v : Fin n → (Fin N → 𝔽₂), LinearIndependent 𝔽₂ v ∧ ∀ j, v j ∈ U j := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v, hv, mem⟩ := ih (fun j ↦ U j.succ) fun j ↦ Nat.le_of_succ_le (hu j.succ)
    have ne : ¬U 0 ≤ span 𝔽₂ (Set.range v) := by
      intro le
      have lim : finrank 𝔽₂ (span 𝔽₂ (Set.range v)) ≤ n :=
        (finrank_range_le_card v).trans (by simp)
      exact Nat.not_succ_le_self n ((hu 0).trans ((finrank_mono le).trans lim))
    obtain ⟨u, h, outside⟩ := Set.not_subset.mp
      (show ¬(↑(U 0) : Set (Fin N → 𝔽₂)) ⊆ ↑(span 𝔽₂ (Set.range v)) from ne)
    refine ⟨Fin.cons u v, hv.finCons outside, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using mem i

/-- Simultaneously hide arbitrary disjoint blocks, keeping a linear decoder. -/
theorem encode_blocks {n N K σ : ℕ}
    (V : Fin K → (Fin N → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂))
    (room : n + σ ≤ N) (B : Fin K → Set (Fin n)) (disj : DisjointBlocks B) :
    ∃ (E : (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin N → 𝔽₂))
      (D : (Fin N → 𝔽₂) →ₗ[𝔽₂] (Fin n → 𝔽₂)),
      (∀ x, D (E x) = x) ∧ ∀ a, DependsOn (fun x ↦ V a (E x)) (B a)ᶜ := by
  classical
  let U (j : Fin n) : Submodule 𝔽₂ (Fin N → 𝔽₂) :=
    if h : ∃ a, j ∈ B a then LinearMap.ker (V h.choose) else ⊤
  have dim (j : Fin n) : n ≤ finrank 𝔽₂ (U j) := by
    by_cases h : ∃ a, j ∈ B a
    · rw [show U j = LinearMap.ker (V h.choose) by unfold U; rw [dif_pos h]]
      have hr := (V h.choose).finrank_range_add_finrank_ker
      have hs := (LinearMap.range (V h.choose)).finrank_le
      simp only [Module.finrank_pi, Fintype.card_fin] at hr hs
      omega
    · rw [show U j = ⊤ by unfold U; rw [dif_neg h]]
      simpa [Module.finrank_pi] using (show n ≤ N by omega)
  obtain ⟨v, hv, mem⟩ := independent_choice U dim
  have invis (a : Fin K) (j : Fin n) (hj : j ∈ B a) : V a (v j) = 0 := by
    have h : ∃ i, j ∈ B i := ⟨a, hj⟩
    have ha : h.choose = a := by
      by_contra ne
      exact Set.disjoint_left.mp (disj ne) h.choose_spec hj
    have hh := mem j
    rw [show U j = LinearMap.ker (V a) by unfold U; rw [dif_pos h, ha]] at hh
    exact hh
  let E : (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin N → 𝔽₂) :=
    { toFun := fun x ↦ ∑ j, x j • v j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have ker : LinearMap.ker E = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x h ↦ funext (Fintype.linearIndependent_iff.mp hv x h)
  obtain ⟨D, hD⟩ := E.exists_leftInverse_of_injective ker
  refine ⟨E, D, fun x ↦ DFunLike.congr_fun hD x, ?_⟩
  intro a x y eq
  change V a (∑ j, x j • v j) = V a (∑ j, y j • v j)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ B a
  · simp [map_smul, invis a j hj]
  · rw [eq j hj]

end SumsOfProducts
