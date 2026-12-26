import Front.GateShape

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem moveGate_time :
    ComputableInPolyTime (fun z : ℕ × LaneGate ↦ moveGate z.1 z.2)
      (encProd encNat encLaneGate) encLaneGate := by
  have offset := fst encNat encLaneGate
  have gate := snd encNat encLaneGate
  unfold encLaneGate at gate
  exact gate.fst'.prod
    ((binary_add' offset gate.snd'.fst').prod (binary_add' offset gate.snd'.snd'))

private theorem moveRow_time :
    ComputableInPolyTime (fun z : RowLayer × ℕ ↦ z.1.2.map (moveGate (z.2 * z.1.1)))
      (encProd encRowLayer encUnary) (encList encLaneGate) := by
  have layer := fst encRowLayer encUnary
  have row := unary_to_binary.comp (snd encRowLayer encUnary)
  unfold encRowLayer at layer
  exact ComputableInPolyTime.mapWith moveGate_time (binary_mul' row layer.fst') layer.snd'

private theorem repeatLayer_time :
    ComputableInPolyTime (fun z : ℕ × RowLayer ↦ repeatLayer z.1 z.2)
      (encProd encUnary encRowLayer) (encList encLaneGate) :=
  flatMapWith moveRow_time (snd encUnary encRowLayer)
    (ComputableInPolyTime.range.comp (fst encUnary encRowLayer))

theorem repeatCode_time {c : RowBuilder} (h : ComputableInPolyTime c encWidthSetup encRowCode) :
    ComputableInPolyTime (repeatCode c) encProductSetup encGateCode := by
  have header := fst encHeader (encList encNat)
  unfold encHeader at header
  have code := h.comp (header.fst'.prod (snd encHeader (encList encNat)))
  exact ComputableInPolyTime.mapWith repeatLayer_time header.snd' code

end Front
