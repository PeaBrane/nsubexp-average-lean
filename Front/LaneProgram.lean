import Front.LaneArgs
import Front.LaneState
import Front.LaneTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Compile a sequence of shared layers. Bounds need only hold for the
generated programs, including the programs generated on malformed inputs. -/
theorem LaneBudget.execute {code : ProductInput → LaneCode} {xs : ProductInput → List ℕ}
    (budget : LaneBudget code) (gen : FromProducts encLaneCode code)
    (init : ProductBatch encNat xs) :
    ProductBatch encNat (fun v => (code v).foldl laneStep (xs v)) := by
  obtain ⟨depth,inst,target⟩ := budget
  have count : Bounded prodWidth prodVolume (fun v => stateCount (code v) (xs v)) :=
    init.1.itemCount.add target
  have width : Narrow prodWidth (fun v => stateWidth (code v) (xs v)) :=
    (init.2.add inst).add (Narrow.one _)
  have size : Bounded prodWidth prodVolume (fun v => stateSize (code v) (xs v)) :=
    count.mul (((Narrow.two _).mul width).add (Narrow.one _))
  have small : Narrow prodWidth (fun v => lanePassWidth (code v) (xs v)) :=
    (inst.add width).add ((((count.add gen.length).add target).add target).prod_size)
  have vol : Bounded prodWidth prodVolume (fun v => lanePassVolume (code v) (xs v)) :=
    (((size.scale 2).add ((Narrow.one _).bounded _)).add gen.length).add target
  refine ⟨gen.passes (step := laneStep) init.1 laneStep_time depth small vol ?_ ?_, ?_⟩
  · intro v i
    have h := lane_state (code v) (xs v) i.val
    exact lane_args (code v) (xs v) _ _ (List.getElem_mem _) h.1 h.2
      (lane_state_size (code v) (xs v) i.val)
  · intro v i _
    apply (lane_state_size (code v) (xs v) i).trans
    unfold lanePassVolume
    omega
  · refine width.mono fun v => ?_
    simpa only [List.take_length, wordMax] using (lane_state (code v) (xs v) (code v).length).2

end Front
