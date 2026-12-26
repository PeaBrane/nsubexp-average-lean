import Front.ReplyTime

namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool}

theorem signedMul_time {a b : α → SignedBit}
    (ha : ComputableInPolyTime a e encPairBit) (hb : ComputableInPolyTime b e encPairBit) :
    ComputableInPolyTime (fun x => signedMul (a x) (b x)) e encPairBit := by
  have f : ComputableInPolyTime (fun y : SignedBit × SignedBit => signedMul y.1 y.2)
      (encProd encPairBit encPairBit) encPairBit := of_finite _
  exact f.comp (ha.prod hb)

theorem rowReply_time {p r i : α → ℕ} {c : α → Raw} {k : α → NumberedKey}
    {z : α → List Bool} {b : α → Bool × Bool}
    (hp : ComputableInPolyTime p e encUnary) (hc : ComputableInPolyTime c e Boolean.encCode)
    (hr : ComputableInPolyTime r e encUnary) (hk : ComputableInPolyTime k e encKey)
    (hi : ComputableInPolyTime i e encUnary) (hz : ComputableInPolyTime z e encBits)
    (hb : ComputableInPolyTime b e encPairBit) :
    ComputableInPolyTime (fun x => rowReply (p x) (c x) (r x) (k x) (i x) (z x) (b x))
      e encPairBit := by
  unfold encKey at hk
  unfold encPairBit at hb
  have t := rowCode_time hp hc hr hk.fst'
  unfold encTerm at t
  have sign := ComputableInPolyTime.ite (flagEq_time hi (const 0)) t.fst' (const (true, false))
  simp only [decide_eq_true_eq] at sign
  have left := replyBit_time hp t.snd'.fst' hk.snd'.fst' hi hz hb.fst'
  have right := replyBit_time hp t.snd'.snd' hk.snd'.snd' hi hz hb.snd'
  exact signedMul_time (signedMul_time sign (left.prod (const false))) (right.prod (const false))

theorem evaluateReply_time :
    ComputableInPolyTime evaluateReply
      (encProd encMeta (encProd encSlot (encProd encPairBit encPairBit))) encPairBit := by
  have m := fst encMeta (encProd encSlot (encProd encPairBit encPairBit))
  have q := snd encMeta (encProd encSlot (encProd encPairBit encPairBit))
  have s := q.fst'
  have b := q.snd'
  unfold encSlot at s
  unfold encMeta at m
  have z := bitsAppend s.snd'.snd'.fst' s.snd'.snd'.snd'
  exact signedMul_time
    (rowReply_time m.fst'.fst' m.snd' s.fst'.fst' s.snd'.fst'.fst' s.fst'.snd' z b.fst')
    (rowReply_time m.fst'.fst' m.snd' s.fst'.fst' s.snd'.fst'.snd' s.fst'.snd' z b.snd')

/-- Compute the signed base factors for any stream of short factor records. -/
theorem evaluateSlot_time {xs : TableInput → List FactorSlot} (hx : Batch encSlot xs) :
    Batch encPairBit (fun v => (xs v).map (evaluateSlot v)) :=
  hx.process issue_time evaluateReply_time

end Front
