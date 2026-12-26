import Front.Node
import Front.PairRank

namespace Front
open Finset

variable {I E X P J R : Type} [Fintype I] [Fintype J] [CommRing R] [DecidableEq E]

abbrev Parent (I X P J R : Type) := J → I × Bool → Points (I × Bool) (P ⊕ X) → R

def splitTerm (g : Parent I X P J R) (u : Finset E → X → Bool)
    (q : Finset E → Points (I × Bool) P) (b : Bool) (j : J) (C : Finset E) (i : I)
    (z : Points I (X × Bool)) : R :=
  g j (i,b) (decodePair (u C) (q C) z)

def half (g : Parent I X P J R) (u : Finset E → X → Bool)
    (q : Finset E → Points (I × Bool) P) (b : Bool) (z : Points I (X × Bool))
    (C : Finset E) (j : J) : R :=
  ∏ i, splitTerm g u q b j C i z

def rebuild (A B : Finset E → R) (D : R) (C : Finset E) : R :=
  (∑ T ∈ C.powerset, (-1 : R) ^ (C.card - T.card) *
    ∑ i ∈ range (C.card + 1), rankedZeta A i T * rankedZeta B (C.card - i) T) - D

/-- Three families of smaller presentations suffice to recover all parent entries.
The data u and q specify the permutation and the fixed prefixes. -/
def Reduces (S : Finset (Finset E)) (J : Type) [Fintype J] (s : ℕ)
    (u : Finset E → X → Bool) (q : Finset E → Points (I × Bool) P)
    (f : Points (I × Bool) (P ⊕ X) → R) : Prop :=
  ∃ A B D : Finset E → Points I (X × Bool) → R,
    (∀ U, Presented (J × ↥S) s (A U)) ∧
    (∀ V, Presented (J × ↥S) s (B V)) ∧
    (∀ C ∈ S, Presented (J × ↥S × ↥S) s (D C)) ∧
    ∀ C ∈ S, ∀ z, f (decodePair (u C) (q C) z) =
      rebuild (fun U => A U z) (fun V => B V z) (D C z) C

end Front
