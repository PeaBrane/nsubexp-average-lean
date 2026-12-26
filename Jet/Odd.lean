import Jet.Boost
import Jet.Margin
import Jet.OddLine
import Jet.OddXor
import Jet.OddRecover

/-! From correlation with an amplified low-degree function to a shallow
circuit for each bit at every field point, with additive depth loss. -/
namespace Jet.Odd
open Cslib Cslib.Code Cslib.Circuits Cslib.BitString

variable {u w d : ℕ}

noncomputable def outputBit (hw : w ≠ 0)
    (P : (Fin u → BinaryField w) → BinaryField w) (j : Fin w) : BooleanFunction (u*w) :=
  fun z => BinaryField.equivBits hw
    (P ((pointEquiv (BinaryField.equivBits hw).toEquiv).symm z)) j

def Shallow (hw : w ≠ 0) (P : (Fin u → BinaryField w) → BinaryField w) (D : ℕ) :=
  ∀ j, Easy (outputBit hw P j) D

theorem reconstruct {e r a : ℕ} (hw : w ≠ 0)
    (P : (Fin u → BinaryField w) → BinaryField w)
    (deg : Chain.Degree P d) (small : d + 2 ≤ 2^w)
    {g : BooleanFunction (reps w d (2^e) * (u*w+w) + r)}
    (easy : Easy g a)
    (gap : 1 / (2 : ℝ)^e <
      correlation (binaryPredictor (padded r (amp d (2^e) hw P))) (binaryPredictor g)) :
    Shallow hw P (a + 2 + 100000 * (logSize u + logSize w + logSize d + (e+1))) := by
  classical
  obtain ⟨C,depth,agree⟩ := agreement_padded (f := amp d (2^e) hw P) easy gap
  obtain ⟨C₁,R,ev,low,err⟩ :=
    decode (d := d) (m := 2^e) hw (Nat.one_le_pow e 2 (by decide)) P C agree
  have room : d + 2 ≤ Fintype.card (BinaryField w) :=
    small.trans_eq (BinaryField.card hw).symm
  let ν := nonzeroNodes room
  intro j
  obtain ⟨V,fixed⟩ := directions hw P R deg ν (nonzeroNodes_ne_zero room) err j
  obtain ⟨D,ok,hd⟩ := recover hw P R C₁ ev ν j V fixed
  refine ⟨D,?_,?_⟩
  · have bound := odd_recon_le u w d (2^e)
    rw [show logSize (2^e) = e+1 by unfold logSize; rw [Nat.log_pow Nat.one_lt_two]] at bound
    unfold trials delta at low
    omega
  · intro z
    let enc : BinaryField w ≃ BitString w := (BinaryField.equivBits hw).toEquiv
    have eq := ok ((pointEquiv enc).symm z)
    rw [pointBits_pointEquiv_symm] at eq
    exact eq

end Jet.Odd
