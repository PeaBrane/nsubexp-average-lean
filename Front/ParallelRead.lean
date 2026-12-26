import Front.BatchPair
import Front.MapPoly

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

private theorem zip_map_right {A B C : Type} (f : A × B → C) (g : A → B) (xs : List A) :
    List.zipWith (Function.curry f) xs (xs.map g) = xs.map fun x => f (x,g x) := by
  induction xs with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons (f (x,g x))) ih

variable {X A B C S : Type} {n len : X → ℕ} {e : X ↪ List Bool}
  {a : A ↪ List Bool} {b : B ↪ List Bool} {c : C ↪ List Bool} {s : S ↪ List Bool}

theorem Fast.itemCount {xs : X → List A} (run : Fast n len e (encList a) xs) :
    Bounded n len (fun v => (xs v).length) := by
  refine run.length.mono fun v => ?_
  rw [Cslib.Encoding.length_encList]
  omega

/-- Read one indexed value per instruction, then combine it with that instruction. -/
theorem Fast.oneRead {par : X → S} {xs : X → List A} {table : X → List B}
    (hp : Fast n len e s par) (hx : Fast n len e (encList a) xs)
    (ht : Fast n len e (encList b) table)
    (wp : Narrow n (fun v => (s (par v)).length))
    (wx : Narrow n (fun v => listMax (fun x => (a x).length) (xs v)))
    (wt : Narrow n (fun v => listMax (fun y => (b y).length) (table v)))
    (logRead : Narrow n (fun v => Nat.log2 ((table v).length + (xs v).length + 1)))
    (logZip : Narrow n (fun v => Nat.log2 ((xs v).length + (xs v).length + 1)))
    (fallback : B) {index : S × A → ℕ}
    (hi : ComputableInPolyTime index (encProd s a) encNat) {combine : A × B → C}
    (hc : ComputableInPolyTime combine (encProd a b) c) :
    Fast n len e (encList c)
      (fun v => (xs v).map fun x => combine (x, (table v).getD (index (par v,x)) fallback)) := by
  have qs := hp.mapWith hx hx.itemCount wp wx index hi
  have wq := stream_narrow wp wx index hi
  have df : Fast n len e b (fun _ => fallback) :=
    (hp.poly wp (ComputableInPolyTime.const fallback)).1
  have wd := Narrow.const n (b fallback).length
  have got := df.gather ht qs ht.itemCount qs.itemCount wd wt wq
    (by simpa only [List.length_map] using logRead)
  simp only [List.map_map, Function.comp_def] at got
  have wg : Narrow n (fun v => listMax (fun y => (b y).length)
      ((xs v).map fun x => (table v).getD (index (par v,x)) fallback)) := by
    refine (wt.add wd).mono fun v => ?_
    apply listMax_le
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    rw [List.getD_eq_getElem?_getD]
    cases h : (table v)[index (par v,x)]? with
    | none => exact Nat.le_add_left _ _
    | some z =>
      exact (le_listMax (f := fun y => (b y).length) (List.mem_of_getElem? h)).trans
        (Nat.le_add_right _ _)
  have result := hx.zipWith got combine hc hx.itemCount got.itemCount wx wg
    (by simpa only [List.length_map] using logZip)
  simp only [zip_map_right] at result
  exact result

end Front
