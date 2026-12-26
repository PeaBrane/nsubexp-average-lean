import Front.Entry
import Front.MapPoly
import Front.Widths
import Front.Gather
import Front.Scan

namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM

/-- The decoder description is available on the actual pair of tapes. -/
theorem Source.descriptor (S : Source) :
    FromPair Boolean.encCode (fun u => (S.D u.1).code) ∧
    Narrow widthIn (fun u => (Boolean.encCode (S.D u.1).code).length) :=
  input_fast.poly input_narrow S.dtime

theorem false_fast : FromPair encBool (fun _ => false) :=
  (input_fast.poly input_narrow (ComputableInPolyTime.const false)).1

theorem bounded_list {A : Type} {a : A ↪ List Bool} {f : Input → List A}
    (run : FromPair (encList a) f) : Bounded widthIn volumeIn (fun u => (f u).length) := by
  refine run.length.mono fun u => ?_
  rw [Cslib.Encoding.length_encList]
  omega

theorem bool_width (f : Input → List Bool) :
    Narrow widthIn (fun u => listMax (fun b => (encBool b).length) (f u)) := by
  apply (Narrow.one widthIn).mono
  intro u
  apply listMax_le
  intro b _
  cases b <;> decide

theorem bits_at {queries : Input → List ℕ}
    (hq : FromPair (encList encNat) queries)
    (hw : Narrow widthIn (fun u => listMax (fun i => (encNat i).length) (queries u))) :
    FromPair (encList encBool) (fun u => (queries u).map fun i => u.2.getD i false) := by
  have ht := bounded_list guess_bits
  have hl := bounded_list hq
  exact false_fast.gather guess_bits hq ht hl (Narrow.const _ _) (bool_width _) hw
    (ht.add hl).log_width

theorem interval {f : Input → ℕ} (hf : FromPair encNat f) (h : Bounded widthIn volumeIn f) :
    FromPair (encList encNat) (fun u => List.range (f u)) ∧
    Narrow widthIn (fun u => listMax (fun i => (encNat i).length) (List.range (f u))) := by
  refine ⟨hf.range h h.nat_width, h.nat_width.mono fun u => ?_⟩
  apply listMax_le
  intro i hi
  simp only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact (List.mem_range.mp hi).trans (Nat.lt_size_self _)

end Front
