import Front.ReplyValue

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool}

theorem flagEq_time {k i : α → ℕ} (hi : ComputableInPolyTime i e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => decide (i x = k x)) e encBool := by
  have test : ComputableInPolyTime (fun t : Bool × Bool => t.1 && t.2)
      (encProd encBool encBool) encBool := of_finite _
  have both := test.comp ((unary_le' hi hk).prod (unary_le' hk hi))
  simpa only [Function.comp_def, ← Bool.decide_and, ← le_antisymm_iff] using both

theorem oneFlag_time {k j i : α → ℕ} {b : α → Bool}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encNat)
    (hi : ComputableInPolyTime i e encUnary) (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x => oneFlag (k x) (j x) (i x) (b x)) e encBool := by
  have z := ComputableInPolyTime.ite (binary_lt' hj (const 1)) hb (const false)
  have w := ComputableInPolyTime.ite (flagEq_time hi hk) z (const true)
  simpa only [oneFlag, decide_eq_true_eq, Nat.lt_one_iff] using w

theorem replyBit_time {p j i : α → ℕ} {t : α → AtomCode} {z : α → List Bool} {b : α → Bool}
    (hp : ComputableInPolyTime p e encUnary) (ht : ComputableInPolyTime t e encAtom)
    (hj : ComputableInPolyTime j e encNat) (hi : ComputableInPolyTime i e encUnary)
    (hz : ComputableInPolyTime z e encBits) (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x => replyBit (p x) (t x) (j x) (i x) (z x) (b x)) e encBool := by
  unfold encAtom at ht
  have a := ht.snd'.snd'.snd'
  have bit := listGetD_binary (encA := encBool) false (bitsToList.comp hz) a
  have test := binary_lt' a (unary_to_binary.comp (wordLen_time.comp hp))
  have index : ComputableInPolyTime
      (fun x => if (t x).2.2.2 < wordLen (p x) then 1 else 0) e encUnary := by
    simpa only [Function.comp_def, decide_eq_true_eq] using
      (ComputableInPolyTime.ite (encMid := encUnary) test (const 1) (const 0))
  exact ComputableInPolyTime.ite ht.fst' hb
    (ComputableInPolyTime.ite ht.snd'.fst' (oneFlag_time index hj hi bit)
      (oneFlag_time (const 0) hj hi ht.snd'.snd'.fst'))

end Front
