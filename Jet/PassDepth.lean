import Jet.SiteCost
import Jet.Walk

/-! The actual suffix predicate is shallow, including checks of proposed
lines at the two endpoints and at a fresh challenge. -/
namespace Jet.Chain
open Cslib

variable {V : Type} [DecidableEq V] {w s m d : ℕ} {hw : w ≠ 0}

def roundCost (w s d : ℕ) :=
  213 + (bitsCost w + (bitsCost w + (parityCost (s+1) + (bitsCost w + (d+1)))))

def testCost (w s m d : ℕ) := allCost (m+1) + roundCost w s d

theorem pass_checks {n j : ℕ} {ops : List (Stage V)} {f : Fn V (BinaryField w)}
    (sites : Fin (s+1) ↪ BinaryField w) (claim : ℕ → Fn V (BinaryField w))
    (hj : j < ops.length) (hc : LocalDepth hw (claim j) d)
    (hp : LocalDepth hw (claim (j+1)) d)
    (x : BitString n → Point V (BinaryField w)) (y : BitString n → BinaryField w)
    (hx : ∀ i, Bits hw (fun z => x z i) 1) (hy : Bits hw y 1) :
    Checks (fun z => (test f ops claim (atSites sites ops claim)).passes j (x z) (y z))
      (roundCost w s d) := by
  let A := parityCost (s+1) + (bitsCost w + (d+1))
  let R := atSites sites ops claim
  have a0 := site_bits sites ops claim hc x _ hx (Bits.constant hw n 0)
  have a1 := site_bits sites ops claim hc x _ hx (Bits.constant hw n 1)
  have ay := site_bits sites ops claim hc x y hx hy
  have combine : Bits hw (fun z =>
      op ops j (x z) ((R j (x z)).eval 0) ((R j (x z)).eval 1)) (bitsCost w + A) := by
    simp only [op,dif_pos hj]
    exact ((hx (stageAt ops j hj).2).mono (by unfold A; omega : 1 ≤ A)).ternary
      a0 a1 (stageAt ops j hj).1.apply
  have child := hc (fun z => step ops j (x z) (y z)) (step_bits ops j hx hy)
  have left := Bits.eq ((hp x hx).mono (by unfold A; omega : d+1 ≤ bitsCost w + A)) combine
  have right := Bits.eq (ay.mono (Nat.le_add_left A (bitsCost w)))
    (child.mono (by unfold A; omega))
  exact Checks.and left right

theorem test_checks {ops : List (Stage V)} {f : Fn V (BinaryField w)}
    (sites : Fin (s+1) ↪ BinaryField w) (claim : ℕ → Fn V (BinaryField w))
    (len : m ≤ ops.length) (terminal : LocalDepth hw f d)
    (low : ∀ i ≤ m, LocalDepth hw (claim i) d) (x₀ : Point V (BinaryField w)) :
    Checks (fun z => (test f ops claim (atSites sites ops claim)).accepts m x₀
      ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm z))
      (testCost w s m d) := by
  apply walk_checks (d := roundCost w s d) hw
  · intro j _ x y hx hy
    exact step_bits ops j hx hy
  · intro j hj x y hx hy
    exact pass_checks sites claim (hj.trans_le len) (low j hj.le) (low _ hj) x y hx hy
  · intro x hx
    have check := Bits.eq (low 0 (Nat.zero_le _) x hx) (terminal x hx)
    apply Checks.mono _ (show bitsCost w + (d+1) ≤ roundCost w s d by unfold roundCost; omega)
    simpa only [test,SuffixTest.ofLines,truth_zero] using check

end Jet.Chain
