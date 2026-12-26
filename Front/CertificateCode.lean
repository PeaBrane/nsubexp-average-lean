import Front.PrefixTime
import Front.CountBound
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

namespace Front.Source
open Cslib Cslib.Encoding Cslib.Circuits Boolean Boolean.SuccinctVerifier Turing.MultiTapeTM

variable (S : Source) (s : Polynomial ℕ)

def headLen (x : List Bool) := certLength (S.r x) (s.eval x.length)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem headLen_time : ComputableInPolyTime (S.headLen s) encBits encUnary := by
  have size := (unary_eval s).comp length_bits
  have total := unary_add' S.rtime size
  exact unary_add' (unary_add' size total)
    (unary_mul' size (unary_add' (const 3) (unary_mul' (const 2) total)))

theorem headLen_narrow : Narrow List.length (S.headLen s) := by
  obtain ⟨d, hd⟩ := (prefix_time (S.headLen_time s)).2
  refine ⟨d, fun x => ?_⟩
  simpa [Turing.MultiTapeTM.encBits_apply, widthIn] using hd (x, [])

noncomputable def compiled (x w : List Bool) : Circuit Boolean.signature (S.width x) 1 :=
  (certificateCircuit (S.D x) (s.eval x.length) (tapePrefix (S.headLen s) (x,w))).mapInputs
    (Fin.castLE (S.qbound x))

theorem compiled_of_decoded {x w : List Bool} {W : Circuit Boolean.signature (S.r x) 1}
    (h : decodeCertificate (S.r x) (s.eval x.length) (tapePrefix (S.headLen s) (x,w)) = some W) :
    S.compiled s x w = S.checker x W := by
  rw [compiled, certificateCircuit_of_decode_eq_some _ h]
  rfl

theorem compiled_reject {x w : List Bool}
    (h : decodeCertificate (S.r x) (s.eval x.length) (tapePrefix (S.headLen s) (x,w)) = none) :
    ¬ ∀ y o, (S.compiled s x w).eval Boolean.interpretation y o = false := by
  intro hf
  have bad := hf (fun _ => false) 0
  simp [compiled, Circuit.eval_mapInputs, certificateCircuit, h, Boolean.interpretation] at bad

theorem compiled_size (x w : List Bool) :
    (S.compiled s x w).size ≤ (S.D x).size + 3 * s.eval x.length + 17 :=
  size_certificateCircuit_le (S.D x) _ _

end Front.Source
