import Front.RepeatRows
import Front.RepeatTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem repeatRows_time :
    ComputableInPolyTime (fun z : ℕ × RowCode => repeatRows z.1 z.2)
      (encProd encUnary encRowCode) encRowCode := by
  have first := unary_to_binary.comp (fst encUnary encRowLayer)
  have second := snd encUnary encRowLayer
  unfold encRowLayer at second
  have layer := (binary_mul' first second.fst').prod repeatLayer_time
  exact ComputableInPolyTime.mapWith layer (fst encUnary encRowCode) (snd encUnary encRowCode)

end Front
