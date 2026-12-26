import Front.Envelope
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch

/-! Time bounds for scans and lookups. Only time is limited in the target class. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {X A B : Type} {n len : X → ℕ}
    {e : X ↪ List Bool} {a : A ↪ List Bool} {b : B ↪ List Bool}

def Fast (n len : X → ℕ) (e : X ↪ List Bool) (a : A ↪ List Bool) (f : X → A) : Prop :=
  ∃ T S, ComputableInOWithOutput f e a T S ∧ Bounded n len T

theorem Narrow.const (n : X → ℕ) (c : ℕ) : Narrow n (fun _ => c) :=
  ⟨c, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩

theorem Fast.length {f : X → A} (hf : Fast n len e a f) :
    Bounded n len (fun x => (a (f x)).length) := by
  obtain ⟨_, _, runs, h⟩ := hf
  obtain ⟨c, hc⟩ := runs.length_le_time
  refine ((h.add ((Narrow.one n).bounded len)).mul (Narrow.const n c)).mono (fun x => ?_)
  exact (hc x).trans_eq (Nat.mul_comm _ _)

theorem Fast.prod {f : X → A} {g : X → B} (hf : Fast n len e a f) (hg : Fast n len e b g) :
    Fast n len e (encProd a b) (fun x => (f x, g x)) := by
  obtain ⟨_, _, r, h⟩ := hf
  obtain ⟨_, _, s, k⟩ := hg
  exact ⟨_, _, r.prod s, h.add k⟩

theorem Fast.after {f : X → A} {g : A → B} {T S : A → ℕ} (hf : Fast n len e a f)
    (run : ComputableInOWithOutput g a b T S) (bound : Bounded n len (fun x => T (f x))) :
    Fast n len e b (fun x => g (f x)) := by
  obtain ⟨_, _, r, h⟩ := hf
  exact ⟨_, _, run.comp r, h.add bound⟩

theorem Fast.range {f : X → ℕ} (hf : Fast n len e encNat f)
    (hf' : Bounded n len f) (hbits : Narrow n (fun x => (encNat (f x)).length)) :
    Fast n len e (encList encNat) (fun x => List.range (f x)) := by
  obtain ⟨d, run⟩ := computableInO_listRange
  exact hf.after run ((hf'.add ((Narrow.one n).bounded len)).mul ((hbits.add (Narrow.one n)).pow d))

end Front
