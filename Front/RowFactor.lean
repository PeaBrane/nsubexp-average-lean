import Front.AtomFactor

namespace Front
open Cslib.Circuits SumsOfProducts

abbrev RowTerm (N : ℕ) := Fin 4 × Fin N × Fin N

variable {p K L g N m : ℕ} (h : 2 ≤ K)

def monomialFactor (T : Wire p g → Table (blocks p K L) N) (t : Monomial p g)
    (j : Fin N × Fin N) (i : Fin K) (z : Fin p → 𝔽₂) : ℤ :=
  pointWeight ⟨0, by omega⟩ i t.sign *
    atomFactor h T t.left j.1 i z * atomFactor h T t.right j.2 i z

theorem monomialFactor_eq (T : Wire p g → Table (blocks p K L) N)
    (pos : 0 < N) (t : Monomial p g) (z : Fin p → 𝔽₂) :
    ∑ j, ∏ i, monomialFactor h T t j i z =
      t.value (toBool z) (fun w => readTable (T w) z) := by
  simp only [monomialFactor, Finset.prod_mul_distrib, prod_pointWeight, Fintype.sum_prod_type]
  rw [Monomial.value, ← atomFactor_eq h T pos, ← atomFactor_eq h T pos]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

variable (C : Circuit Boolean.signature p m)
    (T : Wire p C.size → Table (blocks p K L) N) (r : RowIndex C)

def rowFactor (j : RowTerm N) := monomialFactor h T (rowTerms C r j.1) j.2

theorem rowFactor_eq (pos : 0 < N) (z : Fin p → 𝔽₂) :
    ∑ j, ∏ i, rowFactor h C T r j i z =
      rowError C (toBool z) (fun w => readTable (T w) z) r := by
  rw [← rowTerms_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => monomialFactor_eq h T pos (rowTerms C r k) z

theorem rowFactor_ignores (j : RowTerm N) (i : Fin K) :
    DependsOn (rowFactor h C T r j i) (blocks p K L i)ᶜ := by
  intro z y agree
  unfold rowFactor monomialFactor
  rw [@atomFactor_ignores _ _ _ _ _ h T (rowTerms C r j.1).left j.2.1 i z y agree,
    @atomFactor_ignores _ _ _ _ _ h T (rowTerms C r j.1).right j.2.2 i z y agree]

end Front
