import Front.Lane

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

private theorem lane_input_bound :
    Bounded laneWidth laneVolume (fun v ↦ (encLaneInput v).length) := by
  refine ⟨0, fun v ↦ ?_⟩
  simp only [laneVolume, pow_zero, mul_one]
  omega

private theorem lane_layer : FromLane encLaneLayer (fun v ↦ v.2) :=
  ⟨_, _, (ComputableInDegree.snd (encList encNat) encLaneLayer).inO_one, lane_input_bound⟩

theorem lane_header : FromLane encLaneHeader (fun v ↦ v.2.1) :=
  lane_layer.after (ComputableInDegree.fst encLaneHeader (encList encLaneGate)).inO_one
    lane_layer.length

theorem lane_header_narrow : Narrow laneWidth (fun v ↦ (encLaneHeader v.2.1).length) := by
  refine ⟨1, fun v ↦ ?_⟩
  simp only [laneWidth, pow_one]
  omega

theorem lane_values : LaneBatch encNat (fun v ↦ v.1) := by
  refine ⟨⟨_, _, (ComputableInDegree.fst (encList encNat) encLaneLayer).inO_one,
    lane_input_bound⟩, 1, fun v ↦ ?_⟩
  simp only [laneWidth, pow_one]
  omega

theorem lane_gates : LaneBatch encLaneGate (fun v ↦ v.2.2) := by
  have run := lane_layer.after
    (ComputableInDegree.snd encLaneHeader (encList encLaneGate)).inO_one lane_layer.length
  refine ⟨run, 1, fun v ↦ ?_⟩
  simp only [laneWidth, pow_one]
  omega

theorem lane_indices : LaneBatch encNat laneIds := by
  have read : ComputableInPolyTime (fun h : LaneHeader ↦ h.2.2) encLaneHeader encNat :=
    (ComputableInPolyTime.snd encUnary (encProd encUnary encNat)).snd'
  obtain ⟨run, bits⟩ := lane_header.poly lane_header_narrow read
  have count : Bounded laneWidth laneVolume (fun v ↦ v.2.1.2.2) := by
    refine ⟨0, fun v ↦ ?_⟩
    simp only [laneVolume, pow_zero, mul_one]
    omega
  change LaneBatch encNat (fun v ↦ List.range v.2.1.2.2)
  refine ⟨run.range count bits, bits.mono fun v ↦ ?_⟩
  apply listMax_le
  intro i hi
  exact length_encNat_mono (List.mem_range.mp hi).le

end Front
