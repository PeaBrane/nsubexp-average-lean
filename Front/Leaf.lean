import Front.LeafBits
import Front.LeafFilter
import Front.LeafSupport
import Front.LeafVolume

/-! One-word leaves of the recursive identity. Each contribution is transformed
only on the coordinates it sees. The inverse on the full word is shared. -/
namespace Front
open Finset

variable {X J I R : Type} [DecidableEq X] [CommRing R]

def leafTerm (l : List X) (W : Finset X) (f : Finset X → R) (U : Finset X) : R :=
  if Disjoint U W then runLayers (-1 : R) (l.filter fun i => decide (i ∉ W)) f U else 0

theorem leafTerm_eq (l : List X) (hl : l.Nodup) (all : ∀ x, x ∈ l)
    (W : Finset X) (f : Finset X → R)
    (ign : ∀ x ∈ W, ∀ T, f T = f (T.erase x)) :
    leafTerm l W f = runLayers (-1 : R) l f := by
  funext U
  unfold leafTerm
  split
  · exact (layers_filter _ _ _ _ _ (by assumption)).symm
  · rename_i overlap
    obtain ⟨i, hi, hW⟩ := Finset.not_disjoint_iff.mp overlap
    exact (omitted_zero l f i hl (all i) (ign i hW) U hi).symm

variable [Fintype J]

theorem leaf_recover (l : List X) (hl : l.Nodup) (all : ∀ x, x ∈ l)
    (W : J → Finset X) (f : J → Finset X → R)
    (ign : ∀ j x, x ∈ W j → ∀ T, f j T = f j (T.erase x)) :
    runLayers (1 : R) l.reverse (fun U => ∑ j, leafTerm l (W j) (f j) U) =
      (fun U => ∑ j, f j U) := by
  have eq : (fun U => ∑ j, leafTerm l (W j) (f j) U) =
      runLayers (-1 : R) l (fun U => ∑ j, f j U) := by
    funext U
    rw [layers_sum_map]
    exact sum_congr rfl fun j _ => congrFun (leafTerm_eq l hl all (W j) (f j) (ign j)) U
  rw [eq]
  simpa only [neg_neg] using undo_layers (-1 : R) l (fun U => ∑ j, f j U)

theorem Presented.leaf [Fintype X] [Fintype I] {a : ℕ} {F : Points I X → R}
    (h : Presented J a F) (size : Fintype.card J = 2 ^ a) (one : Fintype.card I = 1)
    (l : List X) (hl : l.Nodup) (all : ∀ x, x ∈ l) :
    ∃ (W : J → Finset X) (f : J → Finset X → R),
      (∑ j, (univ \ W j).powerset.card) ≤ 2 ^ Fintype.card X ∧
      ∀ U, F (writeSet I U) =
        runLayers (1 : R) l.reverse (fun T => ∑ j, leafTerm l (W j) (f j) T) U := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp one
  letI : Unique I := ⟨⟨i⟩, hi⟩
  obtain ⟨g, hide, eq⟩ := h
  choose W enough seen using hide
  let f (j : J) (T : Finset X) := g j i (writeSet I T)
  have ign : ∀ j x, x ∈ W j → ∀ T, f j T = f j (T.erase x) :=
    fun j x hx T => (seen j i).erase x hx T
  refine ⟨W, f, leaf_volume size W enough, fun U => ?_⟩
  rw [leaf_recover l hl all W f ign, eq]
  exact sum_congr rfl fun j _ => Fintype.prod_unique _

end Front
