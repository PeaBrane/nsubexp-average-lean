import Front.GateRank

namespace Front
open SumsOfProducts

/-- A nonempty set of factors ensures that each extra all-zero row contributes zero. -/
theorem Few.pad {p K N : ℕ} {B : Fin K → Set (Fin p)} {f : (Fin p → 𝔽₂) → ℤ}
    (hf : Few B N f) (hK : 0 < K) : Factored B N f := by
  obtain ⟨n, hn, rows⟩ := hf
  have padding : Factored B (N - n) (fun _ ↦ 0) := by
    refine ⟨fun _ _ _ ↦ 0, ?_, ?_⟩
    · intro j i x y hxy
      rfl
    · intro z
      symm
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hK⟩ : Fin K)) rfl
  simpa only [Nat.add_sub_of_le hn, add_zero] using rows.add padding

/-- Reducing each factor modulo the same integer preserves the designated hidden blocks. -/
theorem Factored.residue {p K N M : ℕ} {B : Fin K → Set (Fin p)} {f : (Fin p → 𝔽₂) → ℤ}
    (hf : Factored B N f) :
    ∃ g : Fin N → Fin K → (Fin p → 𝔽₂) → ZMod M,
      (∀ j i, DependsOn (g j i) (B i)ᶜ) ∧ ∀ z, (f z : ZMod M) = ∑ j, ∏ i, g j i z := by
  obtain ⟨g, hg, eq⟩ := hf
  refine ⟨fun j i z ↦ (g j i z : ZMod M), ?_, ?_⟩
  · intro j i x y hxy
    exact congrArg (fun a : ℤ ↦ (a : ZMod M)) (@hg j i x y hxy)
  · intro z
    simp only [eq z, Int.cast_sum, Int.cast_prod]

end Front
