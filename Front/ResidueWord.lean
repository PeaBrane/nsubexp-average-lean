import Front.ProductSetup

/-! The leading bit of a register stays set across all ring operations. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def residueWord (b x : ℕ) : ℕ := 2^b + x % 2^b

theorem residueWord_cast (b x : ℕ) :
    (residueWord b x : ZMod (2^b)) = (x : ZMod (2^b)) := by
  rw [residueWord, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod, zero_add]

theorem residueWord_size (b x : ℕ) : (encNat (residueWord b x)).length = b + 1 := by
  simp only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  refine le_antisymm (Nat.size_le.mpr ?_) ?_
  · rw [residueWord, pow_succ, mul_two]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos _)) _
  · by_contra! h
    have low := Nat.size_le.mp (Nat.le_of_lt_succ h)
    exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) low

/-- The four codes stand for copy, add, subtract and multiply. -/
def residueOp (b : ℕ) (tag : Bool × Bool) (x y : ℕ) : ℕ :=
  if tag.1 then
    if tag.2 then x * y else x + 2^b - y % 2^b
  else if tag.2 then x + y else x

def ringOp {R : Type} [CommRing R] (tag : Bool × Bool) (x y : R) :=
  if tag.1 then
    if tag.2 then x * y else x - y
  else if tag.2 then x + y else x

theorem residueOp_cast (b : ℕ) (tag : Bool × Bool) (x y : ℕ) :
    (residueOp b tag x y : ZMod (2^b)) = ringOp tag (x : ZMod (2^b)) y := by
  have small : y % 2^b ≤ x + 2^b :=
    (Nat.mod_lt y (Nat.two_pow_pos b)).le.trans (Nat.le_add_left _ _)
  unfold residueOp ringOp
  split
  · split
    · rw [Nat.cast_mul]
    · rw [Nat.cast_sub small, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod, add_zero]
  · split
    · rw [Nat.cast_add]
    · rfl

open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {b x y : α → ℕ} {tag : α → Bool × Bool}

theorem residueWord_time (hb : ComputableInPolyTime b e encUnary)
    (hx : ComputableInPolyTime x e encNat) :
    ComputableInPolyTime (fun v => residueWord (b v) (x v)) e encNat :=
  binary_add' (binary_two_pow.comp hb) (binary_mod_two_pow hx hb)

theorem residueOp_time (hb : ComputableInPolyTime b e encUnary)
    (ht : ComputableInPolyTime tag e encPairBit)
    (hx : ComputableInPolyTime x e encNat) (hy : ComputableInPolyTime y e encNat) :
    ComputableInPolyTime (fun v => residueOp (b v) (tag v) (x v) (y v)) e encNat := by
  unfold encPairBit at ht
  exact ComputableInPolyTime.ite ht.fst'
    (ComputableInPolyTime.ite ht.snd' (binary_mul' hx hy)
      (binary_sub' (binary_add' hx (binary_two_pow.comp hb)) (binary_mod_two_pow hy hb)))
    (ComputableInPolyTime.ite ht.snd' (binary_add' hx hy) hx)

end Front
