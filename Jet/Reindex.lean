import Jet.Check
import Jet.Odd
import Jet.LocalDepth

/-! Reindexing polynomial inputs and translating between pointwise and local circuit depth. -/

namespace Jet.Chain
open Cslib Cslib.BitString Cslib.Circuits

def pull {u : ℕ} {V K : Type} (e : Fin u ≃ V) (f : Fn V K) : Fn (Fin u) K :=
  fun z ↦ f (z ∘ e.symm)

theorem pull_degree {u d : ℕ} {V K : Type} [Field K] (e : Fin u ≃ V) {f : Fn V K}
    (hf : Degree f d) : Degree (pull e f) d :=
  fun x y ↦ hf (x ∘ e.symm) (y ∘ e.symm)

theorem local_of_shallow {u w D : ℕ} {V : Type} {hw : w ≠ 0} (e : Fin u ≃ V)
    {f : Fn V (BinaryField w)} (h : Jet.Odd.Shallow hw (pull e f) D) :
    LocalDepth hw f D := by
  intro n a x hx j
  let enc := (BinaryField.equivBits hw).toEquiv
  let y : BitString n → BitString (u * w) := fun z ↦ pointBits enc (x z ∘ e)
  have hy (p : Fin (u * w)) : Easy (fun z ↦ y z p) a := by
    let ij := finProdFinEquiv.symm p
    exact hx (e ij.1) ij.2
  have heq : (fun z ↦ Odd.outputBit hw (pull e f) j (y z)) =
      (fun z ↦ BinaryField.equivBits hw (f (x z)) j) := by
    funext z
    change enc (f ((pointEquiv enc).symm (pointBits enc (x z ∘ e)) ∘ e.symm)) j =
      enc (f (x z)) j
    rw [pointEquiv_symm_pointBits, show (x z ∘ e) ∘ e.symm = x z by
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]]
  have sub := (h j).subst y hy
  rw [heq] at sub
  exact sub

theorem shallow_of_local {u w D : ℕ} {V : Type} {hw : w ≠ 0} (e : Fin u ≃ V)
    {f : Fn V (BinaryField w)} (h : LocalDepth hw f D) :
    Jet.Odd.Shallow hw (pull e f) D := by
  let enc := (BinaryField.equivBits hw).toEquiv
  let x : BitString (u * w) → Point V (BinaryField w) :=
    fun z ↦ (pointEquiv enc).symm z ∘ e.symm
  have hx (i : V) : Bits hw (fun z ↦ x z i) 0 := by
    intro j
    refine ⟨Circuit.wiring Boolean.signature (fun _ ↦ finProdFinEquiv (e.symm i, j)),
      (Circuit.depth_wiring _).le, ?_⟩
    intro z
    rw [Circuit.eval_wiring]
    exact congrFun (enc.apply_symm_apply (block z (e.symm i))).symm j
  exact fun j ↦ h x hx j

end Jet.Chain
