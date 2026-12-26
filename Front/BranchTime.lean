import Front.ChildLayout
import Front.RepeatRowsTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {A : Type} {a : A ↪ List Bool} {m t k b d : A → ℕ} {l r s : A → RowCode}

theorem branchRows_time (hm : ComputableInPolyTime m a encUnary)
    (ht : ComputableInPolyTime t a encUnary)
    (hk : ComputableInPolyTime k a encUnary) (hb : ComputableInPolyTime b a encUnary)
    (hd : ComputableInPolyTime d a encUnary) (hl : ComputableInPolyTime l a encRowCode)
    (hr : ComputableInPolyTime r a encRowCode) (hs : ComputableInPolyTime s a encRowCode) :
    ComputableInPolyTime
      (fun z => branchRows (m z) (t z) (k z) (b z) (d z) (l z) (r z) (s z)) a encRowCode := by
  have width := unary_mul' hm hk
  have sides := beside_time width (unary_mul' hm hb)
    (repeatRows_time.comp (hm.prod hl)) (repeatRows_time.comp (hm.prod hr))
  exact beside_time (unary_add' width width) (unary_mul' ht hd) sides
    (repeatRows_time.comp (ht.prod hs))

end Front
