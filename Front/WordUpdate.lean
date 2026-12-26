import Front.ResidueWord

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Preserve the size bound on raw inputs as well as initialized registers. -/
def updateWord (b : ℕ) (tag : SignedBit) (x y : ℕ) : ℕ :=
  if (encNat x).length = b + 1 then residueWord b (residueOp b tag x y) else x

theorem updateWord_size (b : ℕ) (tag : SignedBit) (x y : ℕ) :
    (encNat (updateWord b tag x y)).length = (encNat x).length := by
  unfold updateWord
  split
  · rename_i hx
    exact (residueWord_size _ _).trans hx.symm
  · rfl

theorem updateWord_cast {b x : ℕ} (tag : SignedBit) (y : ℕ)
    (hx : (encNat x).length = b + 1) :
    (updateWord b tag x y : ZMod (2^b)) = ringOp tag (x : ZMod (2^b)) y := by
  rw [updateWord, ite_eq_left hx, residueWord_cast, residueOp_cast]

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem updateWord_time {α : Type} {e : α ↪ List Bool} {b x y : α → ℕ} {tag : α → SignedBit}
    (hb : ComputableInPolyTime b e encUnary) (ht : ComputableInPolyTime tag e encPairBit)
    (hx : ComputableInPolyTime x e encNat) (hy : ComputableInPolyTime y e encNat) :
    ComputableInPolyTime (fun v => updateWord (b v) (tag v) (x v) (y v)) e encNat := by
  have test := flagEq_time ((encoding_length encNat).comp hx) (unary_add' hb (const 1))
  have nextValue := residueWord_time hb (residueOp_time hb ht hx hy)
  have run := ComputableInPolyTime.ite test nextValue hx
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

end Front
