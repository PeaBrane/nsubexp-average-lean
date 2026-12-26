import Front.RawSpec
import Front.RawLimit
import Front.ChildLimit
import Front.LimitTime
import Front.VisitRoot

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM SumsOfProducts
open Turing.MultiTapeTM.ComputableInPolyTime

def compilationLimit (C : ℕ) (z : ℕ × List ℕ) :=
  visitLimit z.1 z.2.length + resultLimit z.1 z.2.length ((z.1 + 2) ^ C)

theorem compilationLimit_time (C : ℕ) :
    ComputableInPolyTime (compilationLimit C) encWidthSetup encUnary := by
  exact unary_add' visitLimit_time
      (resultLimit_time (fun p => (p+2)^C) ((unary_pow C).comp
        (unary_add' id' (const 2))))

theorem result_bound {p C : ℕ} (h : Fits p)
    (bounds : widthFactor (Nat.log 2 p / 64) ≤ (p+2)^C ∧
      depthLimit (coreBits p) (Nat.log 2 p / 64) ≤ (p+2)^C) :
    OutputBound (resultGood (coreBits p)) encResult (coreBits p) (Nat.log 2 p / 64)
      (compilationLimit C (p,List.range (2 ^ coreBits p))) := by
  intro I X J _ _ _ _ d n a i c e U z height small terms ok
  obtain ⟨tree,m,keys,out,rows,raw⟩ := ok
  have dp : coreBits p ≤ p :=
    (Nat.mul_le_mul_left (blockCount p) h.room).trans
      (h.words.trans (Nat.sub_le p (blockCount p ^ 2)))
  have hp : 2^d ≤ p := calc
    2^d ≤ blockCount p := Nat.pow_le_pow_right (by decide) height
    _ ≤ blockCount p ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) h.large)
    _ ≤ p := h.fit
  have ha := terms.trans ((Nat.le_mul_of_pos_left n (Nat.two_pow_pos d)).trans (small.trans dp))
  have width : widthFactor d ≤ (p+2)^C := (Nat.mul_le_mul_left 12
    (Nat.pow_le_pow_right (by decide : 0 < 5) height)).trans bounds.1
  have depth : depthLimit (coreBits p) d ≤ (p+2)^C := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 4) height)).trans bounds.2
  obtain ⟨hm,child⟩ := childLimit_bound rows small dp le_rfl width depth
  have reads := rawLimit_bound tree i c e keys hm hp ha (small.trans dp)
  simp only [encResult, length_encProd, raw, compilationLimit, List.length_range]
  exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 child) 1) reads).trans
    (Nat.le_add_left _ _)

end Front
