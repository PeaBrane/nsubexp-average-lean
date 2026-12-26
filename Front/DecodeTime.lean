import Front.PointTime
import Front.ShuffleTime
import Front.MaskTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem decodedLabel_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × DecodeInput => decodedLabel z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encUnary) encDecode) encSubsetLabel := by
  have mn := fst (encProd encUnary encUnary) encDecode
  have z := snd (encProd encUnary encUnary) encDecode
  have ids := pairs_time (rangeBinary_time.comp mn.fst') (rangeBinary_time.comp mn.snd')
  have kept := filterWith decodedBit_time z ids
  have pos := snd encNat (encProd encNat encNat)
  have val := binary_add' (binary_mul' pos.fst' (fst encNat (encProd encNat encNat))) pos.snd'
  exact ComputableInPolyTime.mapWith val (unary_to_binary.comp mn.snd') kept

end Front
