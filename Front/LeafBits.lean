import Front.Node
import SumsOfProducts.Knowledge

/-! Subsets describe all inputs at a leaf with at most one player. -/

namespace Front

open Finset SumsOfProducts

variable {X I R : Type} [DecidableEq X]

def writeSet (I : Type) (T : Finset X) : Points I X :=
  fun _ x ↦ if x ∈ T then 1 else 0

theorem Omits.erase [Subsingleton I] {i : I} {U : Finset X} {f : Points I X → R}
    (h : Omits i U f) (x : X) (hx : x ∈ U) (T : Finset X) :
    f (writeSet I T) = f (writeSet I (T.erase x)) := by
  apply h
  intro j e he
  have hne : e ≠ x := by
    rintro rfl
    exact he.elim (fun hji ↦ hji (Subsingleton.elim j i)) (fun hu ↦ hu hx)
  simp [writeSet, hne]

theorem writeSet_surjective [Subsingleton I] [Fintype X] :
    Function.Surjective (writeSet (X := X) I) := by
  classical
  intro z
  refine ⟨univ.filter (fun x ↦ ∃ j, z j x = 1), ?_⟩
  funext i x
  unfold writeSet
  split
  · rename_i hx
    obtain ⟨j, hj⟩ := (mem_filter.mp hx).2
    rw [← Subsingleton.elim j i]
    exact hj.symm
  · rename_i hx
    exact ((bit_cases (z i x)).resolve_right fun hi ↦
      hx (mem_filter.mpr ⟨mem_univ _, i, hi⟩)).symm

end Front
