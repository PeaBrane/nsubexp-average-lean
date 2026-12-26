import Front.RawAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace Front

open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem rawGate_time :
    ComputableInPolyTime (fun t : Raw × ℕ ↦ rawGate t.1 t.2)
      (encProd Boolean.encCode encUnary) (encProd Boolean.encOp (encList encNat)) :=
  listGetDWithInput (fst Boolean.encCode encUnary).fst' (snd Boolean.encCode encUnary)
    (Boolean.Op.const false, [])

theorem rawArg_time :
    ComputableInPolyTime (fun t : (Raw × ℕ) × ℕ ↦ rawArg t.1.1 t.1.2 t.2)
      (encProd (encProd Boolean.encCode encUnary) encUnary) encNat :=
  listGetDWithInput (rawGate_time.comp (fst (encProd Boolean.encCode encUnary) encUnary)).snd'
    (snd (encProd Boolean.encCode encUnary) encUnary) 0

theorem rawOut_time :
    ComputableInPolyTime (fun t : Raw × ℕ ↦ rawOut t.1 t.2)
      (encProd Boolean.encCode encUnary) encNat :=
  listGetDWithInput (fst Boolean.encCode encUnary).snd' (snd Boolean.encCode encUnary) 0

end Front
