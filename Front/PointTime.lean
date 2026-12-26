import Front.PointProgram

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem decodedBit_time :
    ComputableInPolyTime (fun z : DecodeInput × ℕ × ℕ ↦ decodedBit z.1 z.2)
      (encProd encDecode (encProd encNat encNat)) encBool := by
  have data := fst encDecode (encProd encNat encNat)
  have pos := snd encDecode (encProd encNat encNat)
  unfold encDecode at data
  have q := data.fst'.fst'
  have l := data.fst'.snd'
  have i := pos.fst'
  have j := pos.snd'
  have selector := data.snd'.snd'.snd'
  unfold encTermLabel at selector
  have offset := binary_add' (binary_mul' (binary_sub' i (const 1)) q) j
  have front := ComputableInPolyTime.ite (i.decide_eq' (const 0))
    (binary_testBit_binary selector.fst' j) (binary_testBit_binary data.snd'.fst' offset)
  have t := binary_sub' j q
  have xor : ComputableInPolyTime (fun b : Bool × Bool ↦ b.1 != b.2)
      (encProd encBool encBool) encBool := of_finite _
  have flip := xor.comp ((binary_testBit_binary i (const 0)).prod (decide_mem selector.snd' t))
  have bit := ComputableInPolyTime.ite (encMid := encNat) flip (const 1) (const 0)
  have col := binary_add' (binary_mul' t (const 2)) bit
  have row := binary_mul' (binary_shiftRight' i (const 1)) (binary_mul' l (const 2))
  have back := decide_mem data.snd'.snd'.fst' (binary_add' row col)
  have run := ComputableInPolyTime.ite (binary_lt' j q) front back
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

end Front
