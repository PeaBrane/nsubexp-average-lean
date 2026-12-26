import Front.Butterfly

namespace Front

open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

theorem complement_sum (c : R) (f : Finset X → R) (U : Finset X) :
    (∑ D ∈ U.powerset, c ^ D.card * f (U \ D)) =
      ∑ A ∈ U.powerset, c ^ (U.card - A.card) * f A := by
  have maps (A : Finset X) (_ : A ∈ U.powerset) : U \ A ∈ U.powerset :=
    mem_powerset.mpr sdiff_subset
  have inv (A : Finset X) (hA : A ∈ U.powerset) : U \ (U \ A) = A :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)
  refine sum_nbij' (fun A ↦ U \ A) (fun A ↦ U \ A) maps maps inv inv ?_
  intro D hD
  rw [← card_sdiff_of_subset (show U \ D ⊆ U from sdiff_subset), inv D hD]

theorem ranked_mask (f : Finset X → R) (i : ℕ) (U : Finset X) :
    (∑ A ∈ U.powerset, if A.card = i then f A else 0) = rankedZeta f i U := by
  rw [← sum_filter, rankedZeta, powersetCard_eq_filter]

end Front
