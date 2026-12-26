import Front.Fast
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {X A B : Type} {n len : X → ℕ}
    {e : X ↪ List Bool} {a : A ↪ List Bool} {b : B ↪ List Bool}

/-- Polynomial-time processing of a short output preserves both the time and width bounds. -/
theorem Fast.poly {f : X → A} {g : A → B} (hf : Fast n len e a f)
    (hw : Narrow n (fun x ↦ (a (f x)).length)) (hg : ComputableInPolyTime g a b) :
    Fast n len e b (fun x ↦ g (f x)) ∧ Narrow n (fun x ↦ (b (g (f x))).length) := by
  obtain ⟨T, _, hT, _, run⟩ := hg.exists_computableInO
  obtain ⟨c, d, hcd⟩ := hT.exists_le
  have time : Narrow n (fun x ↦ T (f x)) :=
    ((Narrow.const n c).mul ((hw.add (Narrow.one n)).pow d)).mono fun x ↦ hcd (f x)
  obtain ⟨k, hk⟩ := run.length_le_time
  exact ⟨hf.after run (time.bounded len),
    ((Narrow.const n k).mul (time.add (Narrow.one n))).mono fun x ↦ hk (f x)⟩

end Front
