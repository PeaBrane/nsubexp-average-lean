import Front.Lane

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem lane_log {k : LaneInput → ℕ}
    (le : ∀ v, k v ≤ v.1.length + v.2.2.length + v.2.1.2.2) :
    Narrow laneWidth (fun v ↦ Nat.log2 (k v + (laneIds v).length + 1)) := by
  refine ⟨1, fun v ↦ ?_⟩
  rw [pow_one]
  let m := v.1.length + v.2.2.length + v.2.1.2.2 + v.2.1.2.2
  have bound : k v + (laneIds v).length ≤ m := by
    rw [laneIds, List.length_range]
    exact Nat.add_le_add (le v) le_rfl
  have width : Nat.size m ≤ laneWidth v := Nat.le_add_left _ _
  refine le_trans ?_ (width.trans (Nat.le_add_right _ _))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans
      (Nat.succ_le_of_lt (bound.trans_lt (Nat.lt_size_self m))))

variable {B C : Type} {b : B ↪ List Bool} {c : C ↪ List Bool}

private theorem lane_zip_maps (f : ℕ → B) (g : ℕ → C) (l : List ℕ) :
    List.zipWith (Function.curry (id : B × C → B × C)) (l.map f) (l.map g) =
      l.map fun i ↦ (f i, g i) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (List.cons (f i, g i)) ih

theorem LaneBatch.pair {f : LaneInput → ℕ → B} {g : LaneInput → ℕ → C}
    (hf : LaneBatch b (fun v ↦ (laneIds v).map (f v)))
    (hg : LaneBatch c (fun v ↦ (laneIds v).map (g v))) :
    LaneBatch (encProd b c) (fun v ↦ (laneIds v).map fun i ↦ (f v i, g v i)) := by
  have lg := lane_log (k := fun v ↦ (laneIds v).length) (by
    intro v
    rw [laneIds, List.length_range]
    exact Nat.le_add_left _ _)
  have ident : ComputableInPolyTime id (encProd b c) (encProd b c) := by fun_prop
  have run := hf.1.zipWith hg.1 id ident hf.1.itemCount hg.1.itemCount hf.2 hg.2
    (by simpa only [List.length_map] using lg)
  simp only [lane_zip_maps] at run
  refine ⟨run, ((((Narrow.two laneWidth).mul hf.2).add (Narrow.one laneWidth)).add hg.2).mono
    fun v ↦ ?_⟩
  apply listMax_le
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  rw [Cslib.Encoding.length_encProd]
  have l := le_listMax (f := fun x ↦ (b x).length) (List.mem_map_of_mem (f := f v) hi)
  have r := le_listMax (f := fun x ↦ (c x).length) (List.mem_map_of_mem (f := g v) hi)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 l) le_rfl) r

end Front
