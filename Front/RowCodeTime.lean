import Front.CodeTime

namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool}

theorem rowCode_time {p r : α → ℕ} {c : α → Raw} {k : α → Fin 4}
    (hp : ComputableInPolyTime p e encUnary) (hc : ComputableInPolyTime c e Boolean.encCode)
    (hr : ComputableInPolyTime r e encUnary) (hk : ComputableInPolyTime k e (encFin 4)) :
    ComputableInPolyTime (fun x => rowCode (p x) (c x) (r x) (k x)) e encTerm := by
  have b := unary_to_binary.comp hr
  have lim := unary_add' hp (length_list' hc.fst')
  have index := hc.prod (unary_sub' hr hp)
  have op := (rawGate_time.comp index).fst'
  have args (i : ℕ) := rawArg_time.comp (index.prod (const i))
  have out := rawOut_time.comp (hc.prod (unary_sub' hr lim))
  have input : ComputableInPolyTime (fun x =>
      ![positiveTerm (aWire (r x)), negativeTerm (aCoord (r x)), zeroTerm, zeroTerm] (k x))
      e encTerm := by
    refine finiteMap_time hk (fun i x =>
      ![positiveTerm (aWire (r x)), negativeTerm (aCoord (r x)), zeroTerm, zeroTerm] i) fun i => ?_
    fin_cases i
    · exact posTerm_time (aWire_time b)
    · exact negTerm_time (aCoord_time b)
    · exact const zeroTerm
    · exact const zeroTerm
  have output : ComputableInPolyTime (fun x =>
      ![positiveTerm (aWire (rawOut (c x) (r x - (p x + (c x).1.length)))),
        zeroTerm, zeroTerm, zeroTerm] (k x)) e encTerm := by
    refine finiteMap_time hk (fun i x =>
      ![positiveTerm (aWire (rawOut (c x) (r x - (p x + (c x).1.length)))),
        zeroTerm, zeroTerm, zeroTerm] i) fun i => ?_
    fin_cases i
    · exact posTerm_time (aWire_time out)
    · exact const zeroTerm
    · exact const zeroTerm
    · exact const zeroTerm
  have gate := gateCode_time (args := fun x => rawArg (c x) (r x - p x)) b op args hk
  have result := ComputableInPolyTime.ite (unary_lt' hr hp) input
    (ComputableInPolyTime.ite (unary_lt' hr lim) gate output)
  simpa only [rowCode, ite_apply, decide_eq_true_eq, Function.comp_def] using result

end Front
