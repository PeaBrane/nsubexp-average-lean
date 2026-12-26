import Jet.TransferBool
import Jet.ShortProofs
import Jet.RecordDecision

/-! Pass Boolean computations from Frontier to the certificate calculus.
The clock is polynomial in the encoded word, so the word itself must
be produced in polynomial time. -/
namespace Jet
open Complexity Cslib.Encoding

theorem pdec_of_boolean {α ι : Type} {E : α ↪ List Bool} {f : α → Bool}
    {e : ι → Tree} {x : ι → α}
    (poly : Turing.MultiTapeTM.ComputableInPolyTime f E encBool)
    (input : PTime e (fun a => E (x a))) : PDec e (fun a => f (x a) = true) := by
  obtain ⟨c, d, h⟩ := Turing.MultiTapeTM.computableInPolyTime_exists_timeAndSpace poly
  obtain ⟨M, run⟩ := Front.shared_outputs h
  have clock := (PTime.const c).mulNat (input.length.succ.powConst d)
  refine (M.pdec_outputs input (.const [true]) clock).congr fun a => ?_
  have out := run (x a)
  rw [encBool_apply] at out
  constructor
  · intro yes
    rw [yes] at out
    exact out
  · intro accept
    exact (List.cons.inj (out.unique accept)).1

theorem Tester.pdec {ι : Type} {e : ι → Tree} {n : ι → ℕ} {T : ι → List Bool}
    (W : Tester) (hn : PTime e n) (ht : PTime e T) :
    PDec e (fun a => W.V (n a,T a) = true) := by
  apply pdec_of_boolean (x := fun a => (n a,T a)) W.poly
  change PTime e (fun a =>
    ((List.replicate (n a) true).flatMap (fun b => [true,b]) ++ [false]) ++ T a)
  ptime

theorem verifier_of_frontier {f : List Bool × List Bool → Bool} {t : ℕ → ℕ}
    (poly : Turing.MultiTapeTM.ComputableInPolyTime f (encProd encBits encBits) encBool)
    (short : ShortProofs (fun p => f p = true) t) :
    UniformVerifier t (recognized fun p => f p = true) := by
  refine verifier_of_certificates ?_ short
  apply pdec_of_boolean (x := fun p => p) poly
  change PTime enc (fun p : List Bool × List Bool =>
    (p.1.flatMap (fun b => [true,b]) ++ [false]) ++ p.2)
  ptime

end Jet
