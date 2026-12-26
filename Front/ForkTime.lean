import Front.ForkProgram
import Front.RouteTime
import Front.HiddenTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def encNodeInput := encProd (encProd encUnary encUnary) encLabels
def encForkOutput := encProd encRouteTables (encProd encNodeInput (encProd encNodeInput encNodeInput))

theorem splitNode_time :
    ComputableInPolyTime splitNode (encProd encNodeInput (encList encNat)) encForkOutput := by
  have node := fst encNodeInput (encList encNat)
  have ids := snd encNodeInput (encList encNat)
  unfold encNodeInput at node
  have a := node.fst'.fst'
  have q := unary_sub' (unary_mul' (const 128) (unary_add' a (const 1))) (const 1)
  have l := unary_sub' node.fst'.snd' q
  have oms := suffixTable_time.comp ((q.prod l).prod node.snd')
  have route := buildRoute_time.comp (((a.prod ids).prod l).prod oms)
  have views := (snd encLabels encLabels).comp
    ((snd encRankData (encProd encLabels encLabels)).comp route)
  have arg := l.prod (oms.prod views)
  have len := unary_mul' l (const 2)
  have size := (unary_add' a q).prod len
  have size' := (unary_add' a (unary_mul' (const 2) q)).prod len
  have left := size.prod ((sideTable_time false).comp arg)
  have right := size.prod ((sideTable_time true).comp arg)
  have joint := size'.prod (jointTable_time.comp arg)
  have result := route.prod (left.prod (right.prod joint))
  unfold splitNode
  simpa only [Function.comp_def, prefixWidth, encForkOutput, encNodeInput] using result

end Front
