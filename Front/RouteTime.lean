import Front.MaskTime
import Front.RouteProgram
import Front.RankIOTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def encRouteInput := encProd (encProd encWidthSetup encUnary) encLabels
def encRouteTables := encProd encRankData (encProd encLabels encLabels)

theorem buildRoute_time :
    ComputableInPolyTime buildRoute encRouteInput encRouteTables := by
  have arg := fst (encProd encWidthSetup encUnary) encLabels
  have setup := arg.fst'
  have sets := snd (encProd encWidthSetup encUnary) encLabels
  have ms := buildMasks_time.comp setup
  have sels := buildSelectors_time.comp (setup.prod ms)
  unfold encWidthSetup at setup
  have width := unary_sub' (unary_mul' (const 128) (unary_add' setup.fst' (const 1))) (const 1)
  have coords := rangeBinary_time.comp (unary_add' width (const 1))
  have bits := rangeBinary_time.comp arg.snd'
  have scan := scanWords_time.comp ((bits.prod setup.snd').prod sets)
  unfold encLabels at scan sels
  have views := listTakeWithInput scan (length_list' sels)
  have result := ((coords.prod setup.snd').prod sels).prod (ms.prod views)
  unfold buildRoute
  simpa only [Function.comp_def, encWidthSetup, buildOrientations, prefixWidth, encRouteInput,
    encRouteTables, encRankData, encRankInput, encLabels] using result

end Front
