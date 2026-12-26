import Front.Implements

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def validWidth (p : ℕ) :=
  decide (2 ≤ blockCount p) && decide (blockCount p ^ 2 ≤ p) &&
  decide (blockCount p * wordLen p ≤ shaved p) && decide (coreLen p ≤ wordLen p)

theorem validWidth_iff (p : ℕ) : validWidth p = true ↔ Fits p := by
  simp only [validWidth, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,
    fun h => ⟨⟨⟨h.large,h.fit⟩,h.words⟩,h.room⟩⟩

theorem validWidth_time : ComputableInPolyTime validWidth encUnary encBool := by
  have both : ComputableInPolyTime (fun t : Bool × Bool => t.1 && t.2)
      (encProd encBool encBool) encBool := of_finite _
  have k := block_time
  have sq := (unary_pow 2).comp k
  have width := unary_sub' id' sq
  have len := unary_mul' (unary_mul' (const (2^16)) ((unary_pow 11).comp k))
    (unary_mul' (const 6) sq)
  have ok := both.comp ((unary_le' (const 2) k).prod (unary_le' sq id'))
  have fit := both.comp (ok.prod (unary_le' (unary_mul' k wordLen_time) width))
  exact both.comp (fit.prod (unary_le' len wordLen_time))

def onValid (c : RowBuilder) : RowBuilder := fun z => if validWidth z.1 then c z else []

theorem onValid_time {c : RowBuilder} (poly : ComputableInPolyTime c encWidthSetup encRowCode) :
    ComputableInPolyTime (onValid c) encWidthSetup encRowCode :=
  ComputableInPolyTime.ite (validWidth_time.comp (fst encUnary (encList encNat))) poly (const [])

end Front
