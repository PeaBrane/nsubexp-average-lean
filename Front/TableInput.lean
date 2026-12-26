import Front.Tape
import Front.FullTree

/-! Interface to the remaining arithmetic check. The data are an explicit
circuit description, two unary sizes, and the original tape. -/
namespace Front
open Cslib Cslib.Encoding Cslib.Circuits SumsOfProducts Turing.MultiTapeTM

abbrev Raw := List (Boolean.Op × List ℕ) × List ℕ
abbrev Metadata := (ℕ × ℕ) × Raw
abbrev TableInput := Metadata × List Bool

def encMeta : Metadata ↪ List Bool := encProd (encProd encUnary encUnary) Boolean.encCode
def encTableInput : TableInput ↪ List Bool := encProd encMeta (encList encBool)

def tableWidth (u : TableInput) := (encMeta u.1).length + Nat.size u.2.length
def tableVolume (u : TableInput) := u.2.length + 2 ^ shaved u.1.1.1

def tableInput {p : ℕ} (C : Circuit Boolean.signature p 1) (offset : ℕ) (w : List Bool) :
    TableInput := (((p, offset), C.code), w)

theorem narrow_prod {X A B : Type} {n : X → ℕ} {f : X → A} {g : X → B}
    {a : A ↪ List Bool} {b : B ↪ List Bool}
    (hf : Narrow n (fun x => (a (f x)).length))
    (hg : Narrow n (fun x => (b (g x)).length)) :
    Narrow n (fun x => (encProd a b (f x, g x)).length) := by
  refine ((((Narrow.two n).mul hf).add (Narrow.one n)).add hg).mono fun x => ?_
  rw [Cslib.Encoding.length_encProd]

theorem Fast.then_fast {X A B : Type} {n len : X → ℕ} {width volume : A → ℕ}
    {e : X ↪ List Bool} {a : A ↪ List Bool} {b : B ↪ List Bool} {f : X → A} {g : A → B}
    (hf : Fast n len e a f) (hg : Fast width volume a b g)
    (hw : Narrow n (fun x => width (f x))) (hv : Bounded n len (fun x => volume (f x))) :
    Fast n len e b (fun x => g (f x)) := by
  obtain ⟨_, _, run, d, cost⟩ := hg
  exact hf.after run (((hv.add ((Narrow.one n).bounded len)).mul
    ((hw.add (Narrow.two n)).pow d)).mono fun x => cost (f x))

namespace Source
variable (S : Source) (s : Polynomial ℕ)

noncomputable def feed (u : Input) : TableInput :=
  tableInput (S.compiled s u.1 u.2) (S.headLen s u.1) u.2

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem width_time : ComputableInPolyTime S.width encBits encUnary :=
  unary_add' length_bits (unary_mul' (const S.c)
    (unary_log_two.comp (unary_add' length_bits (const 2))))

theorem feed_time :
    FromPair encTableInput (S.feed s) ∧
    Narrow widthIn (fun u => tableWidth (S.feed s u)) ∧
    Bounded widthIn volumeIn (fun u => tableVolume (S.feed s u)) := by
  obtain ⟨p, hp⟩ := input_fast.poly input_narrow S.width_time
  obtain ⟨h, hh⟩ := input_fast.poly input_narrow (S.headLen_time s)
  obtain ⟨c, hc⟩ := S.compiled_time s
  have hmeta : Narrow widthIn (fun u => (encMeta (S.feed s u).1).length) :=
    narrow_prod (narrow_prod hp hh) hc
  have sz : Narrow widthIn (fun u : Input => Nat.size u.2.length) := by
    refine ⟨1, fun u => ?_⟩
    simp only [pow_one, widthIn]
    omega
  have tape : Bounded widthIn volumeIn (fun u : Input => u.2.length) := bounded_list guess_bits
  exact ⟨(((p.prod h).prod c).prod guess_bits), hmeta.add sz, tape.add S.entries_bound⟩

end Source
end Front
