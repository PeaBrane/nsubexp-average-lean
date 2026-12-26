import Front.BatchFour

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev Queries := (Request × Request) × (Request × Request)
abbrev Replies := (Bool × Bool) × (Bool × Bool)

variable {α β : Type} {a : α ↪ List Bool} {b : β ↪ List Bool} {xs : TableInput → List α}

/-- Each step combines the original record and metadata with the four bits read. -/
theorem Batch.process (hx : Batch a xs)
    {q : Metadata × α → Queries}
    (hq : ComputableInPolyTime q (encProd encMeta a) (encProd encPairReq encPairReq))
    {f : Metadata × α × Replies → β}
    (hf : ComputableInPolyTime f (encProd encMeta (encProd a (encProd encPairBit encPairBit))) b) :
    Batch b (fun u => (xs u).map fun x => f (u.1, x, readFour u (q (u.1, x)))) := by
  have self : Batch a (fun u => (xs u).map (fun x => x)) := by
    have eq : (fun u => (xs u).map id) = xs := by funext u; exact List.map_id _
    rw [show (fun u => (xs u).map fun x => x) = xs from eq]
    exact hx
  have pair := Batch.pair (xs := xs) (b := a) (c := encProd encPairBit encPairBit)
    (f := fun _ x => x) (g := fun u x => readFour u (q (u.1, x))) self (hx.four hq)
  simpa only [List.map_map, Function.comp_def] using pair.withMeta hf

theorem positions_batch : Batch encNat positions := positions_time

end Front
