import Front.Leaf

namespace Front

open Finset SumsOfProducts

variable {I X J R : Type} [Fintype X]

def readSubset (i : I) (z : Points I X) : Finset X :=
  univ.filter fun x ↦ z i x = 1

variable [DecidableEq X]

theorem write_readSubset [Subsingleton I] (i : I) (z : Points I X) :
    writeSet I (readSubset i z) = z := by
  funext k x
  rw [Subsingleton.elim k i]
  rcases bit_cases (z i x) with h | h <;> simp [writeSet, readSubset, h]

variable [Fintype J] [CommRing R]

def leafEval (i : I) (l : List X) (U : J → Finset X)
    (g : J → I → Points I X → R) (z : Points I X) : R :=
  runLayers (1 : R) l.reverse
    (fun T ↦ ∑ j, leafTerm l (U j) (fun A ↦ g j i (writeSet I A)) T) (readSubset i z)

theorem leafEval_eq [Fintype I] (i : I) (l : List X) (U : J → Finset X)
    (g : J → I → Points I X → R) (z : Points I X)
    (hi : ∀ k, k = i) (hl : l.Nodup) (all : ∀ x, x ∈ l)
    (hidden : ∀ j k, Omits k (U j) (g j k)) :
    leafEval i l U g z = ∑ j, ∏ k, g j k z := by
  letI : Unique I := ⟨⟨i⟩, hi⟩
  let f (j : J) (A : Finset X) := g j i (writeSet I A)
  have ign : ∀ j x, x ∈ U j → ∀ T, f j T = f j (T.erase x) :=
    fun j x hx T ↦ (hidden j i).erase x hx T
  calc
    leafEval i l U g z = ∑ j, f j (readSubset i z) :=
      congrFun (leaf_recover l hl all U f ign) (readSubset i z)
    _ = ∑ j, ∏ k, g j k z := by
      refine sum_congr rfl fun j _ ↦ ?_
      change g j i (writeSet I (readSubset i z)) = _
      rw [write_readSubset]
      exact (Fintype.prod_unique (fun k ↦ g j k z)).symm

end Front
