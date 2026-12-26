import Front.NodeProgram
import Front.RowTime
import Front.CoreTime

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem rootNode_time : ComputableInPolyTime rootNode encWidthSetup encNodeInput := by
  have k := block_time.comp (fst encUnary (encList encNat))
  have sq := (unary_pow 2).comp k
  have a := unary_add' (const 4) (unary_mul' (const 5) sq)
  have n := unary_mul' (unary_mul' (const (2^16)) ((unary_pow 11).comp k))
    (unary_mul' (const 6) sq)
  have lt := binary_lt' (snd encNat encNat) (fst encNat encNat)
  have kept := filterWith lt (binary_two_pow.comp a) (snd encUnary (encList encNat))
  have labels := ComputableInPolyTime.mapWith (fst encSubsetLabel encNat)
    (rangeBinary_time.comp n) kept
  exact (a.prod n).prod labels

theorem nodeLeaf_time :
    ComputableInPolyTime nodeLeaf (encProd encNodeInput (encList encNat)) encLeafData := by
  have node := fst encNodeInput (encList encNat)
  have ids := snd encNodeInput (encList encNat)
  unfold encNodeInput at node
  exact (rangeBinary_time.comp node.fst'.snd').prod ((taggedViews_time.comp node.snd').prod ids)

theorem nodeDepth_time :
    ComputableInPolyTime (fun p : ℕ ↦ Nat.log 2 p / 64) encUnary encUnary :=
  (unary_div_const 64).comp unary_log_two

end Front
