import Front.Fit
import Front.Fold
import Front.Views
import Front.Room
import Front.FactorPad

/-! Splitting off the last K² coordinates in the modular identity.
The bound holds for every purported table, even when the checks fail. -/
namespace Front
open Cslib.Circuits SumsOfProducts Filter

variable {p m : ℕ} (C : Circuit Boolean.signature p m)
    (T : WireTables C (layoutAt p))

def score (r : RowIndex C) (z : Fin p → 𝔽₂) : ℤ :=
  rowError C (toBool z) (values C (layoutAt p) T z) r ^ 2

def shaved (p : ℕ) := p - (blockCount p) ^ 2
def omitted (p : ℕ) := blocks (shaved p) (blockCount p) (p / (2 * blockCount p))

def sliced (fit : blockCount p ^ 2 ≤ p) (r : RowIndex C) (z : Fin (shaved p) → 𝔽₂) : ℤ :=
  ∑ u, score C T r ((splitBits fit).symm (z, u))

theorem sliced_valid (fit : blockCount p ^ 2 ≤ p) :
    valid C (layoutAt p) T ↔
      ((∑ r, ∑ z, sliced C T fit r z : ℤ) : ZMod (modulus C (blockCount p))) = 0 := by
  have eq (r : RowIndex C) : (∑ z, score C T r z) = ∑ z, sliced C T fit r z := by
    rw [← (splitBits fit).symm.sum_comp (score C T r), Fintype.sum_prod_type]
    rfl
  change ((∑ z, ∑ r, score C T r z : ℤ) : ZMod (modulus C (blockCount p))) = 0 ↔ _
  rw [Finset.sum_comm]
  simp_rw [eq]

theorem sliced_rank (fit : blockCount p ^ 2 ≤ p) (large : 2 ≤ blockCount p) (r : RowIndex C) :
    Factored (omitted p) (2 ^ (6 * blockCount p ^ 2)) (sliced C T fit r) := by
  have rank : Few (layoutAt p) (2 ^ (5 * blockCount p ^ 2)) (score C T r) :=
    valid_row_rank C _ T large (layoutAt_spec p).1 r
  have h := fold_rank (D := omitted p) rank (splitBits fit)
    (fun u i x y hxy => split_agree (L := p / (2 * blockCount p)) fit u i x y hxy)
  rw [← pow_add, show blockCount p ^ 2 + 5 * blockCount p ^ 2 = 6 * blockCount p ^ 2 by omega] at h
  exact h.pad (by omega)

/-- The number of entries after splitting fits the clock, even with polynomial overhead. -/
theorem Source.sliced_fit (S : Source) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : List Bool, x.length = n →
      Fintype.card (Fin (shaved (S.width x)) → 𝔽₂) * (n + 2)^d ≤ certBits n := by
  filter_upwards [slice_budget S.c d] with n hn
  rintro x rfl
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact hn _ (S.length_le x) le_rfl

theorem sliced_layout : ∀ᶠ p : ℕ in atTop,
    2 ≤ blockCount p ∧ blockCount p ^ 2 ≤ p ∧ DisjointBlocks (omitted p) ∧
      ∀ i, 2 ^ 16 * blockCount p ^ 11 * (6 * blockCount p ^ 2) ≤ (omitted p i).ncard := by
  filter_upwards [six_coordinates, tendsto_blockCount.eventually (eventually_ge_atTop 2)]
    with p fit large
  obtain ⟨enough, small, trim⟩ := fit
  obtain ⟨disj, sizes⟩ := layout_spec small
  exact ⟨large, trim, disj, fun i => enough.trans_eq (sizes i).symm⟩

end Front
