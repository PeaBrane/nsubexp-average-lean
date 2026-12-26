import Front.MergeData
import Front.NodeLeaf
import Front.PointLeaf
import Front.PointLabel
import Front.JoinSpec

namespace Front

variable {I X J : Type} {d n m k D a : ℕ}

def ChildCorrect (net : Network I X J) (D : ℕ) (i : I ≃ Fin (2^d)) (c : X ≃ Fin n)
    (keys : net.Key ≃ Fin m) (out : Points I X ≃ Fin k) (code : ChildCode) : Prop :=
  code.1.1 = m ∧ code.1.2 = serial out (pointLabel i c) ∧ net.BoundedRows D d code.2 keys out

theorem points_count [Fintype I] [Fintype X] (i : I ≃ Fin m) (c : X ≃ Fin n) :
    Nat.card (Points I X) = 2 ^ (m*n) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Fintype.card_congr i, Fintype.card_congr c, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm n]

theorem ChildCorrect.reindex {net : Network I X J} {i : I ≃ Fin (2^d)} {c : X ≃ Fin n}
    {keys : net.Key ≃ Fin m} {out : Points I X ≃ Fin k} {code : ChildCode}
    (good : ChildCorrect net D i c keys out code) {b : ℕ} (eq : Nat.card (Points I X) = b) :
    ∃ y : Points I X ≃ Fin b, ChildCorrect net D i c keys y code := by
  rw [Nat.card_congr out, Nat.card_fin] at eq
  subst b
  exact ⟨out,good⟩

theorem childLeaf_spec [Fintype X] [DecidableEq X] [Fintype J]
    (i : I ≃ Fin (2^0)) (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) (U : J → Finset X)
    (le : n ≤ D) (room : ∀ j, a ≤ (U j).card) (u : I) :
    let data := nodeLeaf (nodeInput e c U, List.range (2^D))
    ∃ (m : ℕ) (keys : LeafIndex U ≃ Fin m) (out : Points I X ≃ Fin (2^n)),
      (tabulateLeaf data).1.1 =
        serial keys (labelTerm U (fun x => (c x).val) (serial c id) (fun j => (e j).val)) ∧
      ChildCorrect (Network.base u (serial c id) U) D i c keys out (childLeaf data) := by
  have unique (v : I) : v = u := i.injective (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨m,keys,out,tab,labels,rows⟩ := nodeLeaf_rows e c U le room u unique
  refine ⟨m,keys,out,tab,?_,?_,rows⟩
  · simp only [childLeaf, tab, serial_length]
  · have h : pointLabel i c = fun x => orderedLabel c (readSubset u x) :=
      funext (pointLabel_leaf i c u)
    rw [h]
    exact labels

end Front
