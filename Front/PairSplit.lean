import Front.Node
import Mathlib.Data.Fintype.BigOperators

/-! Index the two halves and the selector correction by finite product types. -/

namespace Front

theorem prod_halves {I R : Type} [Fintype I] [CommRing R] (f : I × Bool → R) :
    (∏ i, f i) = (∏ i, f (i, false)) * ∏ i, f (i, true) := by
  rw [Fintype.prod_prod_type_right, Fintype.prod_bool, mul_comm]

variable {E J R : Type} [DecidableEq E] [Fintype J] [CommRing R]
    (S : Finset (Finset E)) (W : J → Finset E) (F G : Finset E → J → R)

theorem pairLeft_sigma (U : Finset E) :
    pairLeft S W F U = ∑ t : J × ↥S, if t.2.val ∩ W t.1 = U then F t.2.val t.1 else 0 := by
  simp only [pairLeft, Fintype.sum_prod_type, Finset.univ_eq_attach S]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_attach S]

theorem pairRight_sigma (V : Finset E) :
    pairRight S W G V = ∑ t : J × ↥S, if t.2.val \ W t.1 = V then G t.2.val t.1 else 0 := by
  simp only [pairRight, Fintype.sum_prod_type, Finset.univ_eq_attach S]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_attach S]

theorem pairCorrection_sigma (C : Finset E) :
    pairCorrection S W F G C = ∑ t : J × ↥S × ↥S,
      if (t.2.1.val ∩ W t.1 = C ∩ W t.1 ∧ t.2.2.val \ W t.1 = C \ W t.1) ∧
          t.2.1.val ≠ t.2.2.val then
        F t.2.1.val t.1 * G t.2.2.val t.1
      else 0 := by
  simp only [pairCorrection, Fintype.sum_prod_type, Finset.univ_eq_attach S]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_attach S]

end Front
