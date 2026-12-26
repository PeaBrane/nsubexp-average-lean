import Front.RawProgram
import Front.VisitLimit

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem framedSize_time {X : Type} {e : X ↪ List Bool} {f : X → ℕ}
    (hf : ComputableInPolyTime f e encUnary) :
    ComputableInPolyTime (fun x ↦ 2 * f x + 1) e encUnary :=
  unary_add' (unary_mul' (const 2) hf) (const 1)

private theorem rowCodeBound_time {X : Type} {e : X ↪ List Bool} {d w : X → ℕ}
    (hd : ComputableInPolyTime d e encUnary) (hw : ComputableInPolyTime w e encUnary) :
    ComputableInPolyTime (fun x ↦ rowCodeBound (d x) (w x)) e encUnary := by
  have index := unary_add' hw (const 1)
  have gate := unary_add' (const 15) (unary_mul' (const 3) index)
  have row := unary_add' (framedSize_time index) (unary_mul' hw (framedSize_time gate))
  exact unary_mul' hd (framedSize_time row)

theorem resultLimit_time (B : ℕ → ℕ) (hb : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (fun z : ℕ × List ℕ ↦ resultLimit z.1 z.2.length (B z.1))
      encWidthSetup encUnary := by
  have p := fst encUnary (encList encNat)
  have count := length_list' (snd encUnary (encList encNat))
  have depth := hb.comp p
  have width := unary_mul' depth count
  have index := framedSize_time (unary_add' p (const 1))
  have label := unary_mul' p index
  have header := unary_add' (framedSize_time width) (unary_mul' count (framedSize_time label))
  have child := unary_add' (framedSize_time header) (rowCodeBound_time depth width)
  have slot := unary_add' index (unary_add' index label)
  have entry := unary_add' (const 3) (unary_mul' p (framedSize_time slot))
  have raw := unary_mul' width (framedSize_time entry)
  exact unary_add' (framedSize_time child) raw

end Front
