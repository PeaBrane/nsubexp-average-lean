import Front.Lane

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem lane_shift_time :
    ComputableInPolyTime (fun z : LaneHeader × ℕ ↦ z.2 >>> z.1.2.1)
      (encProd encLaneHeader encNat) encNat := by
  have h := fst encLaneHeader encNat
  unfold encLaneHeader at h
  exact binary_shiftRight' (snd encLaneHeader encNat) (unary_to_binary.comp h.snd'.fst')

private theorem lane_read_time {addr : LaneGate → ℕ}
    (ha : ComputableInPolyTime addr encLaneGate encNat) :
    ComputableInPolyTime (fun z : LaneHeader × LaneGate × ℕ ↦ laneRead z.1.2.1 (addr z.2.1) z.2.2)
      (encProd encLaneHeader (encProd encLaneGate encNat)) encNat := by
  have h := fst encLaneHeader (encProd encLaneGate encNat)
  unfold encLaneHeader at h
  have q := h.snd'.fst'
  have args := snd encLaneHeader (encProd encLaneGate encNat)
  exact binary_add' (binary_mul' (ha.comp args.fst') (binary_two_pow.comp q))
    (binary_mod_two_pow args.snd' q)

theorem lane_left_time :
    ComputableInPolyTime (fun z : LaneHeader × LaneGate × ℕ ↦ laneRead z.1.2.1 z.2.1.2.1 z.2.2)
      (encProd encLaneHeader (encProd encLaneGate encNat)) encNat :=
  lane_read_time (addr := fun g ↦ g.2.1) (snd encPairBit (encProd encNat encNat)).fst'

theorem lane_right_time :
    ComputableInPolyTime (fun z : LaneHeader × LaneGate × ℕ ↦ laneRead z.1.2.1 z.2.1.2.2 z.2.2)
      (encProd encLaneHeader (encProd encLaneGate encNat)) encNat :=
  lane_read_time (addr := fun g ↦ g.2.2) (snd encPairBit (encProd encNat encNat)).snd'

theorem lane_op_time :
    ComputableInPolyTime (fun z : LaneHeader × LaneGate × ℕ × ℕ ↦
      residueWord z.1.1 (residueOp z.1.1 z.2.1.1 z.2.2.1 z.2.2.2))
      (encProd encLaneHeader (encProd encLaneGate (encProd encNat encNat))) encNat := by
  have h := fst encLaneHeader (encProd encLaneGate (encProd encNat encNat))
  unfold encLaneHeader at h
  have args := snd encLaneHeader (encProd encLaneGate (encProd encNat encNat))
  have gate := args.fst'
  unfold encLaneGate at gate
  exact residueWord_time h.fst' (residueOp_time h.fst' gate.fst' args.snd'.fst' args.snd'.snd')

end Front
