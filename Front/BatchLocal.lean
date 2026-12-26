import Front.BatchPair

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem Batch.localMap {α β : Type} {a : α ↪ List Bool} {b : β ↪ List Bool}
    {xs : TableInput → List α} (hx : Batch a xs) {f : α → β}
    (hf : ComputableInPolyTime f a b) : Batch b (fun v ↦ (xs v).map f) :=
  hx.withMeta (f := fun u ↦ f u.2) (hf.comp (ComputableInPolyTime.snd encMeta a))

theorem Batch.context {α β γ : Type} {a : α ↪ List Bool} {b : β ↪ List Bool}
    {c : γ ↪ List Bool} {xs : TableInput → List α} (hx : Batch a xs)
    {s : TableInput → β} (hs : FromTable b s)
    (small : Narrow tableWidth (fun v ↦ (b (s v)).length)) {f : β × α → γ}
    (hf : ComputableInPolyTime f (encProd b a) c) :
    Batch c (fun v ↦ (xs v).map fun x ↦ f (s v, x)) :=
  ⟨hs.mapWith hx.1 (table_list_bound hx.1) small hx.2 f hf, stream_narrow small hx.2 f hf⟩

end Front
