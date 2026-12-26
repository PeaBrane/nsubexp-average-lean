import Jet.Basis
import Jet.Compose
import Jet.Chain
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Point

/-! Coordinatewise circuits and additive depth under substitution. -/

namespace Jet
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

theorem Easy.mono {n d e : ℕ} {f : BooleanFunction n} (hf : Easy f d) (h : d ≤ e) :
    Easy f e := by
  obtain ⟨C,low,ok⟩ := hf
  exact ⟨C,low.trans h,ok⟩

theorem Easy.subst {n m d e : ℕ} {f : BooleanFunction m} (hf : Easy f d)
    (x : BitString n → BitString m) (hx : ∀ i, Easy (fun y => x y i) e) :
    Easy (fun y => f (x y)) (d + e) := by
  obtain ⟨C,low,ok⟩ := hf
  unfold Easy at hx
  choose U depth eval using hx
  refine ⟨C.comp (Circuit.pi U), (Circuit.depth_comp_le _ _).trans
    (Nat.add_le_add low (Circuit.depth_pi_le U depth)), ?_⟩
  intro y
  rw [Circuit.eval_comp, Circuit.eval_pi, show (fun i => (U i).eval interpretation y 0) = x y
    from funext fun i => eval i y]
  exact ok _

theorem easy_const (n : ℕ) (b : Bool) : Easy (n := n) (fun _ => b) 1 :=
  constant_circuit n b

namespace Chain

def Bits {w n : ℕ} (hw : w ≠ 0) (f : BitString n → BinaryField w) (d : ℕ) :=
  ∀ j, Easy (fun z => BinaryField.equivBits hw (f z) j) d

def LocalDepth {V : Type} {w : ℕ} (hw : w ≠ 0) (f : Fn V (BinaryField w)) (d : ℕ) :=
  ∀ {n a : ℕ} (x : BitString n → Point V (BinaryField w)),
    (∀ i, Bits hw (fun y => x y i) a) → Bits hw (fun y => f (x y)) (d + a)

theorem Bits.mono {w n a b : ℕ} {hw : w ≠ 0} {f : BitString n → BinaryField w}
    (h : Bits hw f a) (le : a ≤ b) : Bits hw f b := fun j => (h j).mono le

end Chain
end Jet
