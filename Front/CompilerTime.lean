import Front.CertificateCode
import Front.PadCode
import Front.RowTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-! Construct the padded checker description from x and a short prefix,
including on malformed witness strings. -/
namespace Front.Source
open Cslib Cslib.Encoding Cslib.Circuits Boolean Boolean.SuccinctVerifier Turing.MultiTapeTM

variable (S : Source) (s : Polynomial ℕ)

noncomputable def build (u : Input) :=
  ((certificateCircuit (S.D u.1) (s.eval u.1.length) u.2).mapInputs
    (Fin.castLE (S.qbound u.1))).code

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem build_time :
    ComputableInPolyTime (S.build s) (encProd encBits encBits) Boolean.encCode := by
  have x := fst encBits encBits
  have q := S.qtime.comp x
  have c := computableInPolyTime_certificateCircuitCode (unary_to_binary.comp q)
    (S.rtime.comp x) (((unary_eval s).comp length_bits).comp x)
    (S.dtime.comp x) (snd encBits encBits)
  have width : ComputableInPolyTime S.width encBits encUnary :=
    unary_add' length_bits (unary_mul' (const S.c)
      (unary_log_two.comp (unary_add' length_bits (const 2))))
  have hpad : ComputableInPolyTime (fun u : Input =>
      (([] : List (Boolean.Op × List ℕ)), List.range (S.q u.1)))
      (encProd encBits encBits) Boolean.encCode := (const []).prod (range_binary.comp q)
  refine (Boolean.computableInPolyTime_compCode (unary_to_binary.comp (width.comp x)) c
    hpad).of_enc_eq fun u => ?_
  simp only [Function.comp_apply, certificateCircuitCode_code, build]
  exact congrArg Boolean.encCode (padCode_eq (S.qbound u.1)
    (certificateCircuit (S.D u.1) (s.eval u.1.length) u.2)).symm

theorem compiled_time :
    FromPair Boolean.encCode (fun u => (S.compiled s u.1 u.2).code) ∧
    Narrow widthIn (fun u => (Boolean.encCode (S.compiled s u.1 u.2).code).length) := by
  obtain ⟨read, bound⟩ := prefix_time (S.headLen_time s)
  have pair := input_fast.prod read
  refine pair.poly ?_ (S.build_time s)
  refine ((((Narrow.two widthIn).mul input_narrow).add (Narrow.one widthIn)).add bound).mono
    fun u => ?_
  rw [Cslib.Encoding.length_encProd]

end Front.Source
