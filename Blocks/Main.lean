import Blocks.Columns
import Blocks.Layer
import Blocks.Lift
import Blocks.Scale
import Blocks.Restrict
import Blocks.Language

/-! Disjoint cylinder decompositions at a polynomial number of blocks. -/

namespace SumsOfProducts

open Filter

/-- The linear views in Theorem 6.3 are chosen before the function. This permits the
choice of an encoding adapted to the views, followed by precomposition with its decoder. -/
theorem disjoint_at_scale (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : BoolFun (Fin n), HasDepth f (d * Real.logb 2 n) →
      ∀ B : Fin (blockCount n) → Set (Fin n), DisjointBlocks B →
        IsDisjointSumOnBlocks B (((blockCount n) ^ 2 : ℕ) : ℝ) f := by
  obtain ⟨r, A, scale⟩ := block_scale d
  obtain ⟨e, he, normal⟩ := normal_form r A
  filter_upwards [scale, tendsto_blockCount.eventually normal,
    tendsto_blockCount.eventually (eventually_ge_atTop (2 ^ e))] with n hs hn hk
  obtain ⟨lo, hi, hr, hd⟩ := hs
  obtain ⟨σ, V, hσ, works⟩ := hn (2 * n) lo hi
  have small := view_small he hk hσ
  intro f hf B disj
  obtain ⟨E, D, left, misses⟩ := encode_blocks V (by omega) B disj
  have layered : IsLayered r ((blockCount n) ^ A) (blockCount n) f :=
    layers_of_depth hf hr hd
  obtain ⟨χ, _, valid⟩ := works 0 (Nat.zero_le _) _ (layered.prelinear D)
  refine restrict_products (V := V) (E := E) misses χ ?_
  intro x
  have h := valid (E x) (0 : Fin 0 → 𝔽₂)
  have cancel : (Sum.elim (E x) (0 : Fin 0 → 𝔽₂)) ∘ Sum.inl = E x := rfl
  dsimp only at h ⊢
  rw [cancel, left] at h
  exact h

/-- Every nonuniform NC¹ language has short disjoint products on all prescribed blocks. -/
theorem nc1_disjoint {L : Complexity.Lang} (h : L ∈ Complexity.NC 1) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Fin (blockCount n) → Set (Fin n), DisjointBlocks B →
      IsDisjointSumOnBlocks B (((blockCount n) ^ 2 : ℕ) : ℝ)
        (fun x ↦ if Complexity.atLength L n (fun i ↦ x i = 1) then 1 else 0) :=
  nc1_has_short_disjoint_sums blockCount disjoint_at_scale h

end SumsOfProducts
