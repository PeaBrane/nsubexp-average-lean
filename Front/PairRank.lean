import Front.Pairs
import Front.RankSum

namespace Front
open Finset

/-- The diagonal scalar product, recovered from the ranked transforms
and the off-diagonal correction in Lemma 5.1 of Kintali. -/
theorem recover_diagonal {E I R : Type*} [DecidableEq E] [Fintype I] [CommRing R]
    (S : Finset (Finset E)) (W : I → Finset E) (F G : Finset E → I → R)
    (C : Finset E) (ha : SelectorAdmissible W C) (hC : C ∈ S) :
    (∑ T ∈ C.powerset, (-1 : R) ^ (C.card - T.card) *
      ∑ i ∈ range (C.card + 1), rankedZeta (pairLeft S W F) i T *
        rankedZeta (pairRight S W G) (C.card - i) T) -
      pairCorrection S W F G C = ∑ i, F C i * G C i := by
  rw [ranked_subset_convolution]
  exact pair_identity S W F G C ha hC

end Front
