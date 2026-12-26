import Front.LaneLocal
import Front.LaneInput
import Front.LanePair

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem LaneBatch.withHeader {A B : Type} {a : A ↪ List Bool} {b : B ↪ List Bool}
    {xs : LaneInput → List A} (hx : LaneBatch a xs)
    {f : LaneHeader × A → B} (hf : ComputableInPolyTime f (encProd encLaneHeader a) b) :
    LaneBatch b (fun v => (xs v).map fun x => f (v.2.1,x)) :=
  ⟨lane_header.mapWith hx.1 hx.1.itemCount lane_header_narrow hx.2 f hf,
    stream_narrow lane_header_narrow hx.2 f hf⟩

theorem LaneBatch.pick {A : Type} {a : A ↪ List Bool} {xs : LaneInput → List A}
    (hx : LaneBatch a xs) (len : ∀ v, (xs v).length ≤ v.1.length + v.2.2.length + v.2.1.2.2)
    {q : LaneInput → ℕ → ℕ} (hq : LaneBatch encNat (fun v => (laneIds v).map (q v))) (d : A) :
    LaneBatch a (fun v => (laneIds v).map fun i => (xs v).getD (q v i) d) := by
  have fallback : FromLane a (fun _ => d) :=
    (lane_header.poly lane_header_narrow (ComputableInPolyTime.const d)).1
  have wd := Narrow.const laneWidth (a d).length
  have gets := fallback.gather hx.1 hq.1 hx.1.itemCount hq.1.itemCount wd hx.2 hq.2
    (by simpa only [List.length_map] using lane_log len)
  simp only [List.map_map, Function.comp_def] at gets
  refine ⟨gets, (hx.2.add wd).mono fun v => ?_⟩
  apply listMax_le
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  rw [List.getD_eq_getElem?_getD]
  cases hit : (xs v)[q v i]? with
  | none => exact Nat.le_add_left _ _
  | some z => exact (le_listMax (f := fun x => (a x).length)
      (List.mem_of_getElem? hit)).trans (Nat.le_add_right _ _)

theorem laneStep_time :
    FromLane (encList encNat) (fun v => laneStep v.1 v.2) := by
  have gids := lane_indices.withHeader lane_shift_time
  have gates : LaneBatch encLaneGate (fun v => (laneIds v).map (gateAt v.2)) :=
    lane_gates.pick (fun _ => by omega) gids emptyGate
  have ix : LaneBatch encNat (fun v => (laneIds v).map id) := by
    simpa only [List.map_id] using lane_indices
  have both := LaneBatch.pair gates ix
  have l := both.withHeader lane_left_time
  have r := both.withHeader lane_right_time
  simp only [List.map_map, Function.comp_def, id_eq] at l r
  have left := lane_values.pick (fun _ => by omega) l 0
  have right := lane_values.pick (fun _ => by omega) r 0
  have args := LaneBatch.pair gates (LaneBatch.pair left right)
  have op := args.withHeader lane_op_time
  simp only [List.map_map, Function.comp_def] at op
  exact op.1

end Front
