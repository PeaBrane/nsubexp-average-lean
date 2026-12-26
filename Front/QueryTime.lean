import Front.RawQueries
import Front.RowCodeTime

namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {c : α → Raw} {p r i : α → ℕ}
  {z : α → List Bool}

def encKey : NumberedKey ↪ List Bool := encProd (encFin 4) (encProd encNat encNat)

theorem numberedQuery_time {t : α → AtomCode} {j : α → ℕ}
    (hc : ComputableInPolyTime c e Boolean.encCode)
    (ht : ComputableInPolyTime t e encAtom)
    (hj : ComputableInPolyTime j e encNat)
    (hi : ComputableInPolyTime i e encUnary)
    (hz : ComputableInPolyTime z e encBits) :
    ComputableInPolyTime (fun x => numberedQuery (c x) (t x) (j x) (i x) (z x)) e encRequest := by
  unfold encAtom at ht
  have out := rawOut_time.comp (hc.prod (const 0))
  have w := ComputableInPolyTime.ite ht.fst' ht.snd'.snd'.snd' out
  exact (w.prod hj).prod (hi.prod hz)

theorem numberedRow_time {k : α → NumberedKey}
    (hp : ComputableInPolyTime p e encUnary) (hc : ComputableInPolyTime c e Boolean.encCode)
    (hr : ComputableInPolyTime r e encUnary) (hk : ComputableInPolyTime k e encKey)
    (hi : ComputableInPolyTime i e encUnary) (hz : ComputableInPolyTime z e encBits) :
    ComputableInPolyTime (fun x => numberedRow (p x) (c x) (r x) (k x) (i x) (z x))
      e encPairReq := by
  unfold encKey at hk
  have t := rowCode_time hp hc hr hk.fst'
  unfold encTerm at t
  exact (numberedQuery_time hc t.snd'.fst' hk.snd'.fst' hi hz).prod
    (numberedQuery_time hc t.snd'.snd' hk.snd'.snd' hi hz)

theorem numberedFour_time {k : α → NumberedKey × NumberedKey} {s : α → List Bool}
    (hp : ComputableInPolyTime p e encUnary) (hc : ComputableInPolyTime c e Boolean.encCode)
    (hr : ComputableInPolyTime r e encUnary)
    (hk : ComputableInPolyTime k e (encProd encKey encKey))
    (hi : ComputableInPolyTime i e encUnary) (hz : ComputableInPolyTime z e encBits)
    (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x => numberedFour (p x) (c x) (r x) (k x) (i x) (z x) (s x))
      e (encProd encPairReq encPairReq) :=
  (numberedRow_time hp hc hr hk.fst' hi (bitsAppend hz hs)).prod
    (numberedRow_time hp hc hr hk.snd' hi (bitsAppend hz hs))

end Front
