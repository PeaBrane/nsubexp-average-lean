import Front.ForkProgram
import Front.HiddenSpec

namespace Front

variable {I X J : Type} {d a l s N n : ℕ}

def nodeInput [DecidableEq X] (e : J ≃ Fin (2 ^ a)) (c : X ≃ Fin n) (U : J → Finset X) :
    NodeInput := ((a,n), orderedSets e c U)

def sideOrder {A : Type} (e : J ≃ Fin (2 ^ a)) (p : A ≃ Fin (2 ^ prefixWidth a)) :=
  (blockOrder e p).trans (finCongr (pow_add (2 : ℕ) a (prefixWidth a)).symm)

def jointOrder {A : Type} (e : J ≃ Fin (2 ^ a)) (p : A ≃ Fin (2 ^ prefixWidth a)) :
    J × A × A ≃ Fin (2 ^ (a + 2 * prefixWidth a)) :=
  (blockOrder e (blockOrder p p)).trans (finCongr (by rw [two_mul, pow_add, pow_add]))

variable [Fintype J] [DecidableEq X]

theorem splitNode_spec (pair : I ≃ PairWords d) (cut : X ≃ Prefix a ⊕ Fin l)
    (e : J ≃ Fin (2 ^ a)) (c : X ≃ Fin (prefixWidth a + l))
    (right : ∀ i, (c (cut.symm (.inr i))).val = prefixWidth a + i.val)
    (U : J → Finset X) (hu : ∀ j, s ≤ (U j).card)
    (big : 8 * (a + prefixWidth a) ≤ s - prefixWidth a)
    (width : 2 ^ (prefixWidth a + 1) ≤ N) (fit : 2 ^ l ≤ N) :
    let z := splitNode (nodeInput e c U, List.range N)
    ∃ (r : Routing I X J d a l) (p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)),
      r.pair = pair ∧ r.cut = cut ∧ r.Generated e p N z.1 ∧
      z.2.1 = nodeInput (sideOrder e p) (childIndex l) (r.sideSets U false) ∧
      z.2.2.1 = nodeInput (sideOrder e p) (childIndex l) (r.sideSets U true) ∧
      z.2.2.2 = nodeInput (jointOrder e p) (childIndex l) (r.jointSets U) ∧
      (∀ v t, (s - prefixWidth a) / 4 ≤ (r.sideSets U v t).card) ∧
      (∀ t, (s - prefixWidth a) / 4 ≤ (r.jointSets U t).card) := by
  obtain ⟨r,p,pair_eq,cut_eq,ok,side,joint⟩ := buildRoute_spec pair cut e U hu big width fit
  have suffix := suffixTable_spec e c cut right U
  subst cut
  dsimp only [splitNode, nodeInput]
  rw [Nat.add_sub_cancel_left, suffix]
  refine ⟨r,p,pair_eq,rfl,ok,?_,?_,?_,side,joint⟩
  · rw [ok.side]
    simp only [orderedSets, sideOrder, serial_cast]
  · rw [ok.side]
    simp only [orderedSets, sideOrder, serial_cast]
  · rw [ok.joint]
    simp only [orderedSets, jointOrder, serial_cast]

end Front
