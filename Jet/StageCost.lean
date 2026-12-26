import Jet.Check
import Jet.BitOps
import Jet.ChainTest

/-! Depth of a single elimination or linearization and its two child inputs. -/

namespace Jet.Chain
open Cslib

private theorem update_bits {w n a : ℕ} {hw : w ≠ 0} {V : Type} [DecidableEq V]
    (x : BitString n → Point V (BinaryField w)) (y : BitString n → BinaryField w)
    (hx : ∀ i, Bits hw (fun z ↦ x z i) a) (hy : Bits hw y a) (v i : V) :
    Bits hw (fun z ↦ Function.update (x z) v (y z) i) a := by
  by_cases hi : i = v
  · subst i
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hi] using hx i

/-- The two child evaluations share a depth bound, with one extra layer for constants. -/
theorem apply_local {w d : ℕ} {hw : w ≠ 0} {V : Type} [DecidableEq V]
    {f : Fn V (BinaryField w)} (hf : LocalDepth hw f d) (o : Stage V) :
    LocalDepth hw (applyStage o f) (d + (bitsCost w + 1)) := by
  intro n a x hx
  have hx' (i : V) : Bits hw (fun z ↦ x z i) (a + 1) := (hx i).mono (by omega)
  have branch (b : BinaryField w) :
      Bits hw (fun z ↦ f (Function.update (x z) o.2 b)) (d + (a + 1)) := by
    have hb : Bits hw (fun _ : BitString n ↦ b) (a + 1) := (Bits.constant hw n b).mono (by omega)
    exact hf (fun z ↦ Function.update (x z) o.2 b)
      (update_bits x (fun _ ↦ b) hx' hb o.2)
  have ht : Bits hw (fun z ↦ x z o.2) (d + (a + 1)) := (hx o.2).mono (by omega)
  exact (Bits.ternary ht (branch 0) (branch 1) o.1.apply).mono (by omega)

/-- At a fixed stage and coordinate, taking a child input only selects a wire. -/
theorem step_bits {w n a : ℕ} {hw : w ≠ 0} {V : Type} [DecidableEq V]
    (ops : List (Stage V)) (j : ℕ) {x : BitString n → Point V (BinaryField w)}
    {y : BitString n → BinaryField w} (hx : ∀ i, Bits hw (fun z ↦ x z i) a)
    (hy : Bits hw y a) (i : V) : Bits hw (fun z ↦ step ops j (x z) (y z) i) a := by
  by_cases hj : j < ops.length
  · simpa only [step, dif_pos hj] using update_bits x y hx hy (stageAt ops j hj).2 i
  · simpa only [step, dif_neg hj] using hx i

end Jet.Chain
