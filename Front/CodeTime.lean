import Front.FiniteMap
import Front.RawTerm

namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def encAtom : AtomCode ↪ List Bool :=
  encProd encBool (encProd encBool (encProd encBool encNat))
def encTerm : TermCode ↪ List Bool :=
  encProd (encProd encBool encBool) (encProd encAtom encAtom)

variable {α : Type} {e : α ↪ List Bool} {n : α → ℕ}

theorem aWire_time (hn : ComputableInPolyTime n e encNat) :
    ComputableInPolyTime (fun x => aWire (n x)) e encAtom :=
  (const true).prod ((const false).prod ((const false).prod hn))

theorem aCoord_time (hn : ComputableInPolyTime n e encNat) :
    ComputableInPolyTime (fun x => aCoord (n x)) e encAtom :=
  (const false).prod ((const true).prod ((const false).prod hn))

theorem posTerm_time {t : α → AtomCode} (ht : ComputableInPolyTime t e encAtom) :
    ComputableInPolyTime (fun x => positiveTerm (t x)) e encTerm :=
  (const (true, false)).prod (ht.prod (const (aFixed true)))

theorem negTerm_time {t : α → AtomCode} (ht : ComputableInPolyTime t e encAtom) :
    ComputableInPolyTime (fun x => negativeTerm (t x)) e encTerm :=
  (const (true, true)).prod (ht.prod (const (aFixed true)))

theorem gateCode_time {op : α → Boolean.Op} {args : α → ℕ → ℕ} {k : α → Fin 4}
    (hn : ComputableInPolyTime n e encNat) (ho : ComputableInPolyTime op e Boolean.encOp)
    (ha : ∀ i, ComputableInPolyTime (fun x => args x i) e encNat)
    (hk : ComputableInPolyTime k e (encFin 4)) :
    ComputableInPolyTime (fun x => gateCode (n x) (op x) (args x) (k x)) e encTerm := by
  letI : Nonempty Boolean.Op := ⟨.not⟩
  refine finiteMap_time ho (fun o x => gateCode (n x) o (args x) (k x)) fun o => ?_
  refine finiteMap_time hk (fun i x => gateCode (n x) o (args x) i) fun i => ?_
  have first := posTerm_time (aWire_time hn)
  have arg0 := aWire_time (ha 0)
  have arg1 := aWire_time (ha 1)
  have blank : ComputableInPolyTime (fun _ => zeroTerm) e encTerm := const _
  cases o with
  | const b =>
    fin_cases i
    · exact first
    · exact const (negativeTerm (aFixed b))
    · exact blank
    · exact blank
  | not =>
    fin_cases i
    · exact first
    · exact const (negativeTerm (aFixed true))
    · exact posTerm_time arg0
    · exact blank
  | and =>
    fin_cases i
    · exact first
    · exact (const (true, true)).prod (arg0.prod arg1)
    · exact blank
    · exact blank
  | or =>
    fin_cases i
    · exact first
    · exact negTerm_time arg0
    · exact negTerm_time arg1
    · exact (const (true, false)).prod (arg0.prod arg1)

end Front
