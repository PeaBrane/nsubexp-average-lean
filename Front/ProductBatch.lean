import Front.ProductLog

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {A B : Type} {a : A ↪ List Bool} {b : B ↪ List Bool}
  {xs : ProductInput → List A}

/-- Short records on the input of the reconstruction program. -/
def ProductBatch (a : A ↪ List Bool) (xs : ProductInput → List A) :=
  FromProducts (encList a) xs ∧
    Narrow prodWidth (fun v => listMax (fun x => (a x).length) (xs v))

theorem product_interval {f : ProductInput → ℕ} (run : FromProducts encNat f)
    (count : Bounded prodWidth prodVolume f) :
    ProductBatch encNat (fun v => List.range (f v)) := by
  have bits : Narrow prodWidth (fun v => (encNat (f v)).length) := by
    simpa only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using count.prod_size
  refine ⟨run.range count bits, bits.mono fun v => ?_⟩
  apply listMax_le
  intro i hi
  exact length_encNat_mono (List.mem_range.mp hi).le

theorem ProductBatch.withHeader (hx : ProductBatch a xs) {f : (ℕ × ℕ) × A → B}
    (hf : ComputableInPolyTime f (encProd encHeader a) b) :
    ProductBatch b (fun v => (xs v).map fun x => f (v.1,x)) :=
  ⟨header_fast.mapWith hx.1 hx.1.itemCount header_narrow hx.2 f hf,
    stream_narrow header_narrow hx.2 f hf⟩

theorem ProductBatch.pick (hx : ProductBatch a xs) {qs : ProductInput → List ℕ}
    (hq : ProductBatch encNat qs) (d : A) :
    ProductBatch a (fun v => (qs v).map fun i => (xs v).getD i d) := by
  have hd : FromProducts a (fun _ => d) :=
    (header_fast.poly header_narrow (ComputableInPolyTime.const d)).1
  have width := Narrow.const prodWidth (a d).length
  have m := hx.1.itemCount
  have n := hq.1.itemCount
  refine ⟨hd.gather hx.1 hq.1 m n width hx.2 hq.2 (m.prod_log n),
    (hx.2.add width).mono fun v => ?_⟩
  apply listMax_le
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  rw [List.getD_eq_getElem?_getD]
  cases hit : (xs v)[i]? with
  | none => exact Nat.le_add_left _ _
  | some z => exact (le_listMax (f := fun x => (a x).length)
      (List.mem_of_getElem? hit)).trans (Nat.le_add_right _ _)

theorem ProductBatch.first (hx : ProductBatch a xs) (d : A) :
    FromProducts a (fun v => (xs v).getD 0 d) ∧
    Narrow prodWidth (fun v => (a ((xs v).getD 0 d)).length) := by
  have q : ProductBatch encNat (fun _ => [0]) :=
    ⟨(header_fast.poly header_narrow (ComputableInPolyTime.const [0])).1,
      Narrow.const _ _⟩
  have got := hx.pick q d
  have single : FromProducts (encList a) (fun v => [(xs v).getD 0 d]) := got.1
  have size : Narrow prodWidth (fun v => (encList a [(xs v).getD 0 d]).length) := by
    refine (((Narrow.two prodWidth).mul got.2).add (Narrow.one prodWidth)).mono fun v => ?_
    exact length_encList_le a [(xs v).getD 0 d] (b := listMax (fun x => (a x).length)
      ([0].map fun i => (xs v).getD i d)) (fun _ h => le_listMax (f := fun x => (a x).length) h) |>.trans_eq (one_mul _)
  have read : ComputableInPolyTime (fun l : List A => l.getD 0 d) (encList a) a :=
    ComputableInPolyTime.listGetD_binary d ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0)
  have result := single.poly size read
  simpa using result

end Front
