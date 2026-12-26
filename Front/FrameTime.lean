import Front.FrameRows

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def encFrame := encProd (encProd encUnary encUnary) encRowCode

private theorem copyAt_time {X : Type} {e : X ↪ List Bool} {f : X → ℕ}
    (hf : ComputableInPolyTime f e encNat) :
    ComputableInPolyTime (fun x ↦ copyAt (f x)) e encLaneGate :=
  (const (encOut := encPairBit) (false, false)).prod (hf.prod hf)

private theorem moveGate_time :
    ComputableInPolyTime (fun z : ℕ × LaneGate ↦ moveGate z.1 z.2)
      (encProd encNat encLaneGate) encLaneGate := by
  have offset := fst encNat encLaneGate
  have gate := snd encNat encLaneGate
  unfold encLaneGate at gate
  exact gate.fst'.prod
    ((binary_add' offset gate.snd'.fst').prod (binary_add' offset gate.snd'.snd'))

private theorem frameLayer_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × RowLayer ↦ frameLayer z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encUnary) encRowLayer) encRowLayer := by
  have sides := fst (encProd encUnary encUnary) encRowLayer
  have layer := snd (encProd encUnary encUnary) encRowLayer
  unfold encRowLayer at layer
  have left := unary_to_binary.comp sides.fst'
  have offset := binary_add' left layer.fst'
  have index := unary_to_binary.comp (snd encNat encUnary)
  have head := ComputableInPolyTime.mapWith (copyAt_time index) left
    (ComputableInPolyTime.range.comp sides.fst')
  have middle := ComputableInPolyTime.mapWith moveGate_time left layer.snd'
  have tail := ComputableInPolyTime.mapWith
    (copyAt_time (binary_add' (fst encNat encUnary) index)) offset
    (ComputableInPolyTime.range.comp sides.snd')
  have gates := (listAppend encLaneGate).comp (head.prod middle)
  exact (binary_add' offset (unary_to_binary.comp sides.snd')).prod
    ((listAppend encLaneGate).comp (gates.prod tail))

theorem frameRows_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × RowCode ↦ frameRows z.1.1 z.1.2 z.2)
      encFrame encRowCode :=
  ComputableInPolyTime.mapWith frameLayer_time (fst (encProd encUnary encUnary) encRowCode)
    (snd (encProd encUnary encUnary) encRowCode)

end Front
