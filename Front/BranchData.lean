import Front.FixedViews
import Front.PairSplit

/-! Child indices depend only on the shape of the parent. A rejected
index stays in the table, with a zero factor at every word. -/
namespace Front
open Finset

variable {I E P X J R : Type} [DecidableEq E]
  (S : Finset (Finset E)) (W : J → Finset E)
  (u : Finset E → X → Bool) (q : Finset E → Points (I × Bool) P)
  (U : J → Finset (P ⊕ X))

def sideKey (b : Bool) (C M : Finset E) :=
  if b then C \ M else C ∩ M

def sideFactors [Zero R] (g : Parent I X P J R) (b : Bool) (A : Finset E)
    (t : J × ↥S) (i : I) (z : Points I (X × Bool)) : R :=
  if sideKey b t.2.val (W t.1) = A then splitTerm g u q b t.1 t.2.val i z else 0

def jointFactors [Mul R] [Zero R] (g : Parent I X P J R) (A : Finset E)
    (t : J × ↥S × ↥S) (i : I) (z : Points I (X × Bool)) : R :=
  if (t.2.1.val ∩ W t.1 = A ∩ W t.1 ∧ t.2.2.val \ W t.1 = A \ W t.1) ∧
      t.2.1.val ≠ t.2.2.val then
    splitTerm g u q false t.1 t.2.1.val i z * splitTerm g u q true t.1 t.2.2.val i z
  else 0

variable [DecidableEq X]

def sideHidden (b : Bool) (t : J × ↥S) : Finset (X × Bool) :=
  sideSet (U t.1) (u t.2.val) b

/-- The diagonal is always rejected, independently of the target mask. -/
def jointHidden [Fintype X] (t : J × ↥S × ↥S) : Finset (X × Bool) :=
  if t.2.1.val = t.2.2.val then univ
  else jointSet (U t.1) (u t.2.1.val) (u t.2.2.val)

variable [Fintype X] [Fintype P] [Fintype J] [CommRing R]
  (g : Parent I X P J R)

theorem sideFactors_omits (hidden : ∀ j i, Omits i (U j) (g j i)) (b : Bool) (A : Finset E) :
    ∀ t i, Omits i (sideHidden S u U b t) (sideFactors S W u q g b A t i) := by
  intro t i
  unfold sideFactors
  by_cases test : sideKey b t.2.val (W t.1) = A
  · simp only [if_pos test]
    exact sideSet_omits g u q U hidden b t.1 t.2.val i
  · simp only [if_neg test]
    exact Omits.const _ _ _

theorem jointFactors_omits (hidden : ∀ j i, Omits i (U j) (g j i)) (A : Finset E) :
    ∀ t i, Omits i (jointHidden S u U t) (jointFactors S W u q g A t i) := by
  intro t i
  unfold jointFactors
  by_cases test : (t.2.1.val ∩ W t.1 = A ∩ W t.1 ∧ t.2.2.val \ W t.1 = A \ W t.1) ∧
      t.2.1.val ≠ t.2.2.val
  · simp only [if_pos test, jointHidden, if_neg test.2]
    exact jointSet_omits g u q U hidden t.1 t.2.1.val t.2.2.val i
  · simp only [if_neg test]
    exact Omits.const _ _ _

end Front
