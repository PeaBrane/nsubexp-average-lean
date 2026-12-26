import Front.TreeBudget
import Front.StrideWidth

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def rowCodeBound (d w : ℕ) :=
  d * (2 * (2 * (w + 1) + 1 + w * (2 * (15 + 3 * (w + 1)) + 1)) + 1)

theorem rowCode_bound {d w : ℕ} {cs : RowCode} (depth : cs.length ≤ d) (hw : RowWidth w cs) :
    (encRowCode cs).length ≤ rowCodeBound d w := by
  have num (i : ℕ) (hi : i ≤ w) : (encNat i).length ≤ w + 1 := by
    have bits := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi Nat.lt_two_pow_self)
    omega
  have row (l : RowLayer) (hl : l ∈ cs) :
      (encRowLayer l).length ≤ 2 * (w + 1) + 1 + w * (2 * (15 + 3 * (w + 1)) + 1) := by
    obtain ⟨input, output, valid⟩ := hw l hl
    have gate (a : LaneGate) (ha : a ∈ l.2) :
        (encLaneGate a).length ≤ 15 + 3 * (w + 1) := by
      obtain ⟨i, j⟩ := valid a ha
      have left := num _ (i.le.trans input)
      have right := num _ (j.le.trans input)
      rw [encLaneGate, length_encProd, signed_width, length_encProd]
      omega
    rw [encRowLayer, length_encProd]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (num _ input)) le_rfl)
      ((length_encList_le encLaneGate l.2 gate).trans (Nat.mul_le_mul_right _ output))
  exact (length_encList_le encRowLayer cs row).trans (Nat.mul_le_mul_right _ depth)

end Front
