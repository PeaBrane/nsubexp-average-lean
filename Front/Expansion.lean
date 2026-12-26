import SumsOfProducts.Definitions

/-! Integer sums of products with a fixed number of terms and a hidden block per factor. -/

namespace Front

open SumsOfProducts

/-- Each factor indexed by `i` ignores the coordinates in `B i`. -/
def Factored {p K : ℕ} (B : Fin K → Set (Fin p)) (N : ℕ) (f : (Fin p → 𝔽₂) → ℤ) : Prop :=
  ∃ g : Fin N → Fin K → (Fin p → 𝔽₂) → ℤ,
    (∀ j i, DependsOn (g j i) (B i)ᶜ) ∧ ∀ z, f z = ∑ j, ∏ i, g j i z

namespace Factored

variable {p K N M : ℕ} {B : Fin K → Set (Fin p)} {f g : (Fin p → 𝔽₂) → ℤ}

theorem of_family {ι : Type} [Fintype ι] (e : Fin N ≃ ι)
    (a : ι → Fin K → (Fin p → 𝔽₂) → ℤ) (ha : ∀ j i, DependsOn (a j i) (B i)ᶜ)
    (eq : ∀ z, f z = ∑ j, ∏ i, a j i z) : Factored B N f := by
  refine ⟨fun j ↦ a (e j), fun j ↦ ha (e j), fun z ↦ ?_⟩
  exact (eq z).trans (e.sum_comp (fun j ↦ ∏ i, a j i z)).symm

theorem add (hf : Factored B N f) (hg : Factored B M g) :
    Factored B (N + M) (fun z ↦ f z + g z) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine of_family (ι := Fin N ⊕ Fin M) finSumFinEquiv.symm (Sum.elim a b) ?_ ?_
  · rintro (j | j) i
    · exact ha j i
    · exact hb j i
  · intro z
    simp only [ea z, eb z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem mul (hf : Factored B N f) (hg : Factored B M g) :
    Factored B (N * M) (fun z ↦ f z * g z) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine of_family (ι := Fin N × Fin M) finProdFinEquiv.symm
    (fun j i z ↦ a j.1 i z * b j.2 i z) ?_ ?_
  · intro j i x y hxy
    exact congrArg₂ (fun u v : ℤ ↦ u * v) (@ha j.1 i x y hxy) (@hb j.2 i x y hxy)
  · intro z
    simp only [ea z, eb z, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib]

theorem const (hK : 0 < K) (c : ℤ) : Factored B 1 (fun _ ↦ c) := by
  let k : Fin K := ⟨0, hK⟩
  let a (i : Fin K) := if i = k then c else 1
  have e : ∏ i, a i = c := by
    rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [a]
    · intro i _ hi
      simp [a, hi]
  refine ⟨fun _ i _ ↦ a i, ?_, ?_⟩
  · intro j i x y hxy
    rfl
  · intro z
    simp [e]

theorem neg (hf : Factored B N f) (hK : 0 < K) :
    Factored B N (fun z ↦ -f z) := by
  simpa only [one_mul, neg_one_mul] using (const (B := B) hK (-1)).mul hf

theorem sub (hf : Factored B N f) (hg : Factored B M g) (hK : 0 < K) :
    Factored B (N + M) (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg hK)

end Factored
end Front
