import Front.Fast

/-! Streaming a polynomial-time map over a long list with a shared parameter. -/

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- A shared parameter and each list entry may have polynomial encoded length. -/
theorem Fast.mapWith {X σ α β : Type} {n len : X → ℕ} {e : X ↪ List Bool}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {s : X → σ} {xs : X → List α}
    (hs : Fast n len e encS s) (hxs : Fast n len e (encList encA) xs)
    (hlen : Bounded n len (fun x ↦ (xs x).length))
    (hsWidth : Narrow n (fun x ↦ (encS (s x)).length))
    (hxWidth : Narrow n (fun x ↦ listMax (fun a ↦ (encA a).length) (xs x)))
    (f : σ × α → β) (hf : ComputableInPolyTime f (encProd encS encA) encB) :
    Fast n len e (encList encB) (fun x ↦ (xs x).map fun a ↦ f (s x, a)) := by
  obtain ⟨d, run⟩ := computableInO_streamMapWith f hf
  have input := hs.prod hxs
  have rows := hlen.add ((Narrow.one n).bounded len)
  have width := ((hsWidth.add hxWidth).add (Narrow.one n)).pow d
  exact input.after run (input.length.add (rows.mul width))

end Front
