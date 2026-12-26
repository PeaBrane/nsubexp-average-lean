import Front.Step
import Front.Masked
import Front.PairSplit

/-! The correction terms use the joint omission set for distinct selectors. -/

namespace Front

open Finset

variable {I E X P J R : Type} [Fintype I] [Nonempty I] [Fintype J] [CommRing R]
    [DecidableEq E] [Fintype X] (S : Finset (Finset E)) (W : J → Finset E)
    (g : Parent I X P J R) (u : Finset E → X → Bool) (q : Finset E → Points (I × Bool) P)
    {s : ℕ}

theorem correction_child (room : s ≤ Fintype.card (X × Bool))
    (good : ∀ j C D, C ∈ S → D ∈ S → C ≠ D →
      ∃ U : Finset (X × Bool), s ≤ U.card ∧ ∀ i,
        Omits i U (fun z ↦ splitTerm g u q false j C i z * splitTerm g u q true j D i z))
    (A : Finset E) :
    Presented (J × ↥S × ↥S) s
      (fun z ↦ pairCorrection S W (half g u q false z) (half g u q true z) A) := by
  simp only [pairCorrection_sigma, half, ← Finset.prod_mul_distrib]
  refine present_mask room (fun t : J × ↥S × ↥S ↦
    (t.2.1.val ∩ W t.1 = A ∩ W t.1 ∧ t.2.2.val \ W t.1 = A \ W t.1) ∧
      t.2.1.val ≠ t.2.2.val)
    (fun t i z ↦ splitTerm g u q false t.1 t.2.1.val i z *
      splitTerm g u q true t.1 t.2.2.val i z) ?_
  exact fun t ht ↦ good t.1 t.2.1.val t.2.2.val t.2.1.property t.2.2.property ht.2

end Front
