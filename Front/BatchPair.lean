import Front.ReadSlots
import Front.Zip

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {α β γ : Type} {a : α ↪ List Bool} {b : β ↪ List Bool}
  {c : γ ↪ List Bool} {xs : TableInput → List α}

/-- A stream of short records computable within the table clock. -/
def Batch (e : α ↪ List Bool) (ys : TableInput → List α) : Prop :=
  FromTable (encList e) ys ∧
    Narrow tableWidth (fun u => listMax (fun y => (e y).length) (ys u))

theorem Batch.withMeta (hx : Batch a xs) {f : Metadata × α → β}
    (hf : ComputableInPolyTime f (encProd encMeta a) b) :
    Batch b (fun u => (xs u).map fun x => f (u.1, x)) :=
  ⟨meta_fast.mapWith hx.1 (table_list_bound hx.1) meta_narrow hx.2 f hf,
    stream_narrow meta_narrow hx.2 f hf⟩

private theorem zip_maps (f : α → β) (g : α → γ) (l : List α) :
    List.zipWith (Function.curry (id : β × γ → β × γ)) (l.map f) (l.map g) =
      l.map fun x => (f x, g x) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons (f x, g x)) ih

theorem Batch.pair {f : TableInput → α → β} {g : TableInput → α → γ}
    (hf : Batch b (fun u => (xs u).map (f u)))
    (hg : Batch c (fun u => (xs u).map (g u))) :
    Batch (encProd b c) (fun u => (xs u).map fun x => (f u x, g u x)) := by
  have left := table_list_bound hf.1
  have right := table_list_bound hg.1
  have lg : Narrow tableWidth (fun u =>
      Nat.log2 (((xs u).map (f u)).length + ((xs u).map (g u)).length + 1)) := by
    refine (left.add right).table_size.mono fun u => ?_
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_of_lt (Nat.lt_size_self _)))
  have ident : ComputableInPolyTime id (encProd b c) (encProd b c) := by fun_prop
  have run := hf.1.zipWith hg.1 id ident left right hf.2 hg.2 lg
  simp only [zip_maps] at run
  refine ⟨run, ((((Narrow.two tableWidth).mul hf.2).add (Narrow.one tableWidth)).add hg.2).mono
    fun u => ?_⟩
  apply listMax_le
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [Cslib.Encoding.length_encProd]
  have l := le_listMax (f := fun y => (b y).length) (List.mem_map_of_mem (f := f u) hx)
  have r := le_listMax (f := fun y => (c y).length) (List.mem_map_of_mem (f := g u) hx)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 l) le_rfl) r

end Front
