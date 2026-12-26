import Front.BatchPair
import Front.FactorReads

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {α : Type} {a : α ↪ List Bool} {xs : TableInput → List α}

theorem Batch.bits (hx : Batch a xs) {q : Metadata × α → Request}
    (hq : ComputableInPolyTime q (encProd encMeta a) encRequest) :
    Batch encBool (fun u => (xs u).map fun x => oneRead u (q (u.1, x))) := by
  have req := hx.withMeta hq
  have run := readRequests_time req.1 req.2
  simp only [readRequests, List.map_map, Function.comp_def] at run
  refine ⟨run, (Narrow.one tableWidth).mono fun u => ?_⟩
  apply listMax_le
  intro b _
  cases b <;> decide

def encPairReq := encProd encRequest encRequest
def encPairBit := encProd encBool encBool

theorem Batch.two (hx : Batch a xs) {q : Metadata × α → Request × Request}
    (hq : ComputableInPolyTime q (encProd encMeta a) encPairReq) :
    Batch encPairBit (fun u => (xs u).map fun x =>
      Prod.map (oneRead u) (oneRead u) (q (u.1, x))) := by
  unfold encPairReq at hq
  have left := hx.bits (q := fun t => (q t).1) hq.fst'
  have right := hx.bits (q := fun t => (q t).2) hq.snd'
  exact Batch.pair (xs := xs) (b := encBool) (c := encBool)
    (f := fun u x => oneRead u (q (u.1, x)).1)
    (g := fun u x => oneRead u (q (u.1, x)).2) left right

/-- One batch of four accesses per entry with a short, uniform request generator. -/
theorem Batch.four (hx : Batch a xs)
    {q : Metadata × α → (Request × Request) × (Request × Request)}
    (hq : ComputableInPolyTime q (encProd encMeta a) (encProd encPairReq encPairReq)) :
    Batch (encProd encPairBit encPairBit) (fun u => (xs u).map fun x =>
      readFour u (q (u.1, x))) := by
  have left := hx.two (q := fun t => (q t).1) hq.fst'
  have right := hx.two (q := fun t => (q t).2) hq.snd'
  exact Batch.pair (xs := xs) (b := encPairBit) (c := encPairBit)
    (f := fun u x => Prod.map (oneRead u) (oneRead u) (q (u.1, x)).1)
    (g := fun u x => Prod.map (oneRead u) (oneRead u) (q (u.1, x)).2) left right

end Front
