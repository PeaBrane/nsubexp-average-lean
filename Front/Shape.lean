import Front.Slice
import Front.WordData
import Front.Words

/-! The finite data for the table sum in Kintali's Lemma 5.1.
This file proves a shape and cardinality result only. -/
namespace Front
open Cslib.Circuits SumsOfProducts Filter

def wordLen (p : ℕ) := p / (2 * blockCount p)
abbrev Words (p : ℕ) := Fin (blockCount p) → Fin (wordLen p) → 𝔽₂
abbrev Extra (p : ℕ) := Fin (shaved p - blockCount p * wordLen p) → 𝔽₂

structure Fits (p : ℕ) : Prop where
  large : 2 ≤ blockCount p
  fit : blockCount p ^ 2 ≤ p
  words : blockCount p * wordLen p ≤ shaved p
  room : 2 ^ 16 * blockCount p ^ 11 * (6 * blockCount p ^ 2) ≤ wordLen p

theorem eventually_fits : ∀ᶠ p : ℕ in atTop, Fits p := by
  filter_upwards [six_coordinates, tendsto_blockCount.eventually (eventually_ge_atTop 2)]
    with p h hk
  exact ⟨hk, h.2.2, h.2.1, h.1⟩

variable {p m : ℕ} (h : Fits p) (C : Circuit Boolean.signature p m)
  (T : WireTables C (layoutAt p))

def chunkValue (h : Fits p) (C : Circuit Boolean.signature p m) (T : WireTables C (layoutAt p))
    (r : RowIndex C) (u : Extra p) (w : Words p) : ZMod (modulus C (blockCount p)) :=
  (sliced C T h.fit r ((wordEquiv h.words).symm (w, u)) : ZMod (modulus C (blockCount p)))

theorem chunk_shape (r : RowIndex C) (u : Extra p) :
    WordData (2 ^ (6 * blockCount p ^ 2)) (chunkValue h C T r u) := by
  obtain ⟨g, hg, eq⟩ := (sliced_rank C T h.fit h.large r).residue
    (M := modulus C (blockCount p))
  refine word_data (fun j i w => g j i ((wordEquiv h.words).symm (w, u))) ?_ (fun z => eq _)
  intro j i x y same
  exact @hg j i _ _ (word_agree h.words u i x y same)

theorem chunk_valid (h : Fits p) (C : Circuit Boolean.signature p m) (T : WireTables C (layoutAt p)) :
    valid C (layoutAt p) T ↔ ∑ r, ∑ u, ∑ w, chunkValue h C T r u w = 0 := by
  rw [sliced_valid C T h.fit]
  have heq (r : RowIndex C) :
      ((∑ z, sliced C T h.fit r z : ℤ) : ZMod (modulus C (blockCount p))) =
        ∑ u, ∑ w, chunkValue h C T r u w := by
    rw [← (wordEquiv h.words).symm.sum_comp (sliced C T h.fit r), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Int.cast_sum, chunkValue]
  rw [Int.cast_sum]
  simp_rw [heq]

theorem chunk_volume (h : Fits p) : Fintype.card (Extra p) * Fintype.card (Words p) =
    Fintype.card (Fin (shaved p) → 𝔽₂) := by
  rw [mul_comm, ← Fintype.card_prod]
  exact Fintype.card_congr (wordEquiv h.words).symm

end Front
