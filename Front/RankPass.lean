import Front.Complement
import Front.LayerSum
import Front.Step

/-! Recover the ranked transform and the correction identity using single
coordinate updates. The same list of coordinates serves every rank. -/
namespace Front
open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

theorem layers_all (c : R) (l : List X) (hl : l.Nodup) (all : ∀ x, x ∈ l)
    (f : Finset X → R) (U : Finset X) :
    runLayers c l f U = ∑ A ∈ U.powerset, c ^ (U.card - A.card) * f A := by
  have sub : U ⊆ l.toFinset := fun x _ => List.mem_toFinset.mpr (all x)
  rw [layers_sum _ _ hl, Finset.inter_eq_left.mpr sub, complement_sum]

def upRank (l : List X) (f : Finset X → R) (i : ℕ) : Finset X → R :=
  runLayers 1 l (fun A => if A.card = i then f A else 0)

theorem upRank_eq (l : List X) (hl : l.Nodup) (all : ∀ x, x ∈ l)
    (f : Finset X → R) (i : ℕ) (U : Finset X) :
    upRank l f i U = rankedZeta f i U := by
  rw [upRank, layers_all _ l hl all]
  simp only [one_pow, one_mul, ranked_mask]

def rankProduct (l : List X) (A B : Finset X → R) (k : ℕ) (T : Finset X) : R :=
  ∑ i ∈ range (k + 1), upRank l A i T * upRank l B (k - i) T

def downRank (l : List X) (A B : Finset X → R) (k : ℕ) : Finset X → R :=
  runLayers (-1) l (rankProduct l A B k)

theorem rebuild_by_layers (l : List X) (hl : l.Nodup) (all : ∀ x, x ∈ l)
    (A B : Finset X → R) (D : R) (C : Finset X) :
    downRank l A B C.card C - D = rebuild A B D C := by
  rw [downRank, layers_all _ l hl all, rebuild]
  simp only [rankProduct, upRank_eq l hl all]

end Front
