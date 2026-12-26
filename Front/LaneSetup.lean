import Front.LaneCode
import Front.LaneSemantics
import Front.SumHeader

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev GateBuilder := (ℕ × ℕ) × List ℕ → GateCode
def encGateCode := encList (encList encLaneGate)

def prepareGates (g : GateBuilder) (z : (ℕ × ℕ) × List ℕ) : LaneCode :=
  (g z).map (arrange (sumBits z.1) (freeBits z.1.1))

def generateGates (g : GateBuilder) (v : ProductInput) := prepareGates g (setupProducts v.1)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem lane_free_time : ComputableInPolyTime (fun h : ℕ × ℕ => freeBits h.1)
    encHeader encUnary := by
  have extend : ComputableInPolyTime (fun h : ℕ × ℕ => ((h, ([],[])) : Metadata)) encHeader encMeta :=
    (show ComputableInPolyTime id encHeader encHeader from id').prod
      (const (encOut := Circuits.Boolean.encCode) ([],[]))
  exact freeBits_time.comp extend

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem prepareGates_time {g : GateBuilder}
    (poly : ComputableInPolyTime g encProductSetup encGateCode) :
    ComputableInPolyTime (prepareGates g) encProductSetup encLaneCode := by
  have header := fst encHeader (encList encLaneGate)
  have gates := snd encHeader (encList encLaneGate)
  have q := lane_free_time.comp header
  have count := binary_mul' (unary_to_binary.comp (length_list' gates)) (binary_two_pow.comp q)
  have stamp : ComputableInPolyTime
      (fun z : (ℕ × ℕ) × List LaneGate => arrange (sumBits z.1) (freeBits z.1.1) z.2)
      (encProd encHeader (encList encLaneGate)) encLaneLayer :=
    ((sumBits_time.comp header).prod (q.prod count)).prod gates
  exact ComputableInPolyTime.mapWith stamp (fst encHeader (encList encNat)) poly

end Front
