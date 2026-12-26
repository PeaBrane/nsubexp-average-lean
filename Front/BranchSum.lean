import Front.BranchData
import Front.RankPass

namespace Front
open Finset

abbrev Factors (I X J R : Type) := J → I → Points I X → R

variable {I E P X J R : Type} [Fintype I] [Fintype J] [CommRing R]

def factorSum (g : Factors I X J R) (z : Points I X) := ∑ j, ∏ i, g j i z

variable [Nonempty I] [DecidableEq E] (S : Finset (Finset E)) (W : J → Finset E)
    (u : Finset E → X → Bool) (q : Finset E → Points (I × Bool) P) (g : Parent I X P J R)

private theorem masked_prod (p : Prop) [Decidable p] (f : I → R) :
    (∏ i, if p then f i else 0) = if p then ∏ i, f i else 0 := by
  by_cases h : p
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact prod_eq_zero (mem_univ (Classical.arbitrary I)) rfl

theorem leftFactors_sum (z : Points I (X × Bool)) :
    (fun A => factorSum (sideFactors S W u q g false A) z) =
      pairLeft S W (half g u q false z) := by
  funext A
  rw [pairLeft_sigma]
  simp only [factorSum, sideFactors, sideKey, Bool.false_eq_true, ↓reduceIte, masked_prod, half]

theorem rightFactors_sum (z : Points I (X × Bool)) :
    (fun A => factorSum (sideFactors S W u q g true A) z) =
      pairRight S W (half g u q true z) := by
  funext A
  rw [pairRight_sigma]
  simp only [factorSum, sideFactors, sideKey, ↓reduceIte, masked_prod, half]

theorem jointFactors_sum (z : Points I (X × Bool)) (C : Finset E) :
    factorSum (jointFactors S W u q g C) z =
      pairCorrection S W (half g u q false z) (half g u q true z) C := by
  rw [pairCorrection_sigma]
  simp only [factorSum, jointFactors, masked_prod, prod_mul_distrib, half]

theorem joinFactors (l : List E) (hl : l.Nodup) (all : ∀ t, t ∈ l)
    (C : ↥S) (good : SelectorAdmissible W C.val) (z : Points I (X × Bool)) :
    downRank l (fun A => factorSum (sideFactors S W u q g false A) z)
      (fun B => factorSum (sideFactors S W u q g true B) z) C.val.card C.val -
      factorSum (jointFactors S W u q g C.val) z =
      factorSum g (decodePair (u C.val) (q C.val) z) := by
  rw [leftFactors_sum, rightFactors_sum, jointFactors_sum, rebuild_by_layers l hl all]
  unfold rebuild
  rw [recover_diagonal S W _ _ C.val good C.property]
  exact sum_congr rfl fun j _ => (prod_halves (fun i =>
    g j i (decodePair (u C.val) (q C.val) z))).symm

end Front
