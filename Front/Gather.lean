import Front.Fast

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {X A : Type} {n len : X → ℕ} {e : X ↪ List Bool} {a : A ↪ List Bool}

/-- Batched lookup preserves the time bound, including repeated and out-of-range queries. -/
theorem Fast.gather {dflt : X → A} {table : X → List A} {queries : X → List ℕ}
    (hd : Fast n len e a dflt) (ht : Fast n len e (encList a) table)
    (hq : Fast n len e (encList encNat) queries)
    (htlen : Bounded n len (fun x ↦ (table x).length))
    (hqlen : Bounded n len (fun x ↦ (queries x).length))
    (hdlen : Narrow n (fun x ↦ (a (dflt x)).length))
    (htmax : Narrow n (fun x ↦ listMax (fun v ↦ (a v).length) (table x)))
    (hqmax : Narrow n (fun x ↦ listMax (fun i ↦ (encNat i).length) (queries x)))
    (hlog : Narrow n (fun x ↦ Nat.log2 ((table x).length + (queries x).length + 1))) :
    Fast n len e (encList a) (fun x ↦ (queries x).map fun i ↦ (table x).getD i (dflt x)) := by
  obtain ⟨d, run⟩ := computableInO_listMap_getD a
  have input := (hd.prod ht).prod hq
  have count := (htlen.add hqlen).add ((Narrow.one n).bounded len)
  have width := (((hlog.add hdlen).add htmax).add hqmax).add (Narrow.one n)
  exact input.after run (input.length.add (count.mul (width.pow d)))

end Front
