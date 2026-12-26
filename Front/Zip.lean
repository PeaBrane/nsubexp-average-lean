import Front.Fast

/-! Pointwise pairing of two lists with polynomially bounded entry widths. -/

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {X α β γ : Type} {n len : X → ℕ} {e : X ↪ List Bool}
    {a : α ↪ List Bool} {b : β ↪ List Bool} {c : γ ↪ List Bool}

theorem Fast.zipWith {u : X → List α} {v : X → List β}
    (hu : Fast n len e (encList a) u) (hv : Fast n len e (encList b) v)
    (f : α × β → γ) (hf : ComputableInPolyTime f (encProd a b) c)
    (lu : Bounded n len (fun x ↦ (u x).length)) (lv : Bounded n len (fun x ↦ (v x).length))
    (wu : Narrow n (fun x ↦ listMax (fun y ↦ (a y).length) (u x)))
    (wv : Narrow n (fun x ↦ listMax (fun y ↦ (b y).length) (v x)))
    (hl : Narrow n (fun x ↦ Nat.log2 ((u x).length + (v x).length + 1))) :
    Fast n len e (encList c) (fun x ↦ List.zipWith (Function.curry f) (u x) (v x)) := by
  obtain ⟨d, run⟩ := computableInO_listZipWith f hf
  have lists := hu.prod hv
  have count := (lu.add lv).add ((Narrow.one n).bounded len)
  have width := ((hl.add wu).add wv).add (Narrow.one n)
  exact lists.after run (lists.length.add (count.mul (width.pow d)))

end Front
