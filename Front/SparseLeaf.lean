import Front.LeafRead
import Front.LayerSum

namespace Front

open Finset

variable {I J X R : Type}

private theorem leafTerm_congr [DecidableEq X] [CommRing R] {l : List X} {W : Finset X}
    {f g : Finset X → R} (hl : l.Nodup) (eq : ∀ A, Disjoint A W → f A = g A) (T : Finset X) :
    leafTerm l W f T = leafTerm l W g T := by
  unfold leafTerm
  by_cases hd : Disjoint T W
  · have h : (l.filter fun x ↦ decide (x ∉ W)).Nodup := List.Nodup.filter _ hl
    simp only [if_pos hd, layers_sum (-1 : R) _ h]
    refine sum_congr rfl fun D _ ↦ ?_
    rw [eq (T \ D) (hd.mono_left sdiff_subset)]
  · simp only [if_neg hd]

variable [Fintype X] [DecidableEq X]

/-- Each summand needs only the assignments outside its omitted coordinates. -/
abbrev LeafIndex (U : J → Finset X) := (j : J) × ↥((univ \ U j).powerset)

theorem leafIndex_card [Fintype J] (U : J → Finset X) :
    Fintype.card (LeafIndex U) = ∑ j, (univ \ U j).powerset.card := by
  simp only [LeafIndex, Fintype.card_sigma, Fintype.card_coe]

def leafLoad (i : I) (U : J → Finset X) (g : J → I → Points I X → R) (t : LeafIndex U) : R :=
  g t.1 i (writeSet I t.2.val)

variable [Fintype J] [CommRing R]

def leafFinish (i : I) (l : List X) (U : J → Finset X) (f : LeafIndex U → R)
    (z : Points I X) : R :=
  runLayers (1 : R) l.reverse
    (fun T ↦ ∑ j, leafTerm l (U j)
      (fun A ↦ if h : A ∈ (univ \ U j).powerset then f ⟨j, ⟨A, h⟩⟩ else 0) T)
    (readSubset i z)

theorem leafFinish_load (i : I) (l : List X) (U : J → Finset X)
    (g : J → I → Points I X → R) (hl : l.Nodup) :
    leafFinish i l U (leafLoad i U g) = leafEval i l U g := by
  funext z
  unfold leafFinish leafEval
  refine congrArg (fun F ↦ runLayers (1 : R) l.reverse F (readSubset i z)) ?_
  funext T
  refine sum_congr rfl fun j _ ↦ leafTerm_congr hl ?_ T
  intro A hA
  have ha : A ∈ (univ \ U j).powerset := mem_powerset.mpr (subset_univ_sdiff_iff.mpr hA)
  simp only [dif_pos ha, leafLoad]

end Front
