import Front.TermIndex

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p m : ℕ} (h : Fits p) (C : Circuit Boolean.signature p m)
  (T : WireTables C (layoutAt p)) (r : RowIndex C)

def squareFactor (j : SquareTerm (blockCount p)) (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) :=
  rowFactor (L := wordLen p) h.large C T r j.1 i z *
    rowFactor (L := wordLen p) h.large C T r j.2 i z

theorem squareFactor_eq (z : Fin p → 𝔽₂) :
    ∑ j, ∏ i, squareFactor h C T r j i z = score C T r z := by
  have row := rowFactor_eq (L := wordLen p) h.large C T r (Nat.two_pow_pos _) z
  let v := ∑ j, ∏ i, rowFactor (L := wordLen p) h.large C T r j i z
  refine Eq.trans (b := v * v) ?_ ?_
  · unfold v
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [squareFactor, Finset.prod_mul_distrib]
  · unfold score
    rw [pow_two]
    exact congrArg₂ (fun a b : ℤ => a * b) row row

theorem squareFactor_ignores (j : SquareTerm (blockCount p)) (i : Fin (blockCount p)) :
    DependsOn (squareFactor h C T r j i) (layoutAt p i)ᶜ := by
  intro z y agree
  have keep (k : RowTerm (2 ^ (blockCount p ^ 2))) :=
    (rowFactor_ignores (L := wordLen p) h.large C T r k i) agree
  exact congrArg₂ (fun a b : ℤ => a * b) (keep j.1) (keep j.2)

def slicedFactor (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p))
    (z : Fin (shaved p) → 𝔽₂) :=
  squareFactor h C T r j.2 i ((splitBits h.fit).symm (z,j.1))

theorem slicedFactor_eq (z : Fin (shaved p) → 𝔽₂) :
    ∑ j, ∏ i, slicedFactor h C T r j i z = sliced C T h.fit r z := by
  rw [Fintype.sum_prod_type, sliced]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold slicedFactor
  exact squareFactor_eq h C T r ((splitBits h.fit).symm (z, u))

end Front
