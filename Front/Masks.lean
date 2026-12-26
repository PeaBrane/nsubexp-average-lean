import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.SDiff

/-! # Separated masks from binary words -/

namespace Front

open Finset

/-- The mask selects one of the two copies of each coordinate. -/
def wordMask {n : ℕ} (x : Fin n → Bool) : Finset (Fin n × Bool) :=
  univ.image fun k ↦ (k, x k)

/-- Every disagreement contributes exactly one point to each directed difference. -/
theorem card_wordMask_sdiff {n : ℕ} (x y : Fin n → Bool) :
    (wordMask y \ wordMask x).card = hammingDist x y := by
  symm
  unfold hammingDist wordMask
  refine card_bij (fun k _ ↦ (k, y k)) ?_ ?_ ?_
  · intro k hk
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨k, mem_univ k, rfl⟩, ?_⟩
    intro hx
    obtain ⟨l, _, hl⟩ := mem_image.mp hx
    have he : l = k := congrArg Prod.fst hl
    subst l
    exact (mem_filter.mp hk).2 (congrArg Prod.snd hl)
  · intro k _ l _ he
    exact congrArg Prod.fst he
  · intro p hp
    obtain ⟨hy, hx⟩ := mem_sdiff.mp hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    refine ⟨k, mem_filter.mpr ⟨hk, ?_⟩, rfl⟩
    intro he
    exact hx (mem_image.mpr ⟨k, hk, Prod.ext rfl he⟩)

theorem exists_masks_of_hamming (a : ℕ)
    (h : ∃ f : Fin (2 ^ a) → Fin (64 * (a + 1)) → Bool,
      ∀ i j, i ≠ j → 16 * (a + 1) ≤ hammingDist (f i) (f j)) :
    ∃ W : Fin (2 ^ a) → Finset (Fin (64 * (a + 1)) × Bool),
      ∀ i j, i ≠ j → 16 * (a + 1) ≤ (W j \ W i).card := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i ↦ wordMask (f i), fun i j hij ↦ ?_⟩
  rw [card_wordMask_sdiff]
  exact hf i j hij

theorem selector_bound (a : ℕ) : 2 * (2 ^ a) ^ 2 ≤ (2 : ℕ) ^ (16 * (a + 1)) := by
  calc
    _ = 2 ^ (1 + (a + a)) := by rw [pow_add, pow_add, pow_one, pow_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end Front
