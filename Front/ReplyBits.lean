import Front.SlotTime

namespace Front
open Cslib.Circuits SumsOfProducts

def oneFlag (k j i : ℕ) (b : Bool) : Bool :=
  if i = k then (if j = 0 then b else false) else true

def replyBit (p : ℕ) (t : AtomCode) (j i : ℕ) (z : List Bool) (b : Bool) : Bool :=
  if t.1 then b
  else if t.2.1 then
    oneFlag (if t.2.2.2 < wordLen p then 1 else 0) j i (z.getD t.2.2.2 false)
  else oneFlag 0 j i t.2.2.1

theorem oneFlag_eq {K N : ℕ} (k : Fin K) (j : Fin N) (i : Fin K) (b : Bool) :
    bitInt (oneFlag k.val j.val i.val b) = single k j i (bitInt b) := by
  simp only [oneFlag, single, pointWeight, Fin.val_inj]
  split_ifs <;> rfl

variable {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1)

theorem replyBit_eq (t : Atom p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) (b : Bool) :
    bitInt (replyBit p (atomCode t) j.val i.val (boolsOf z) b) =
      useBit h C t j i z b := by
  cases t with
  | wire _ => rfl
  | fixed c => exact oneFlag_eq ⟨0, by have := h.large; omega⟩ j i c
  | coord a =>
    have eq : (boolsOf z).getD a.val false = decide (z a = 1) := by
      simp [boolsOf, toBool]
    have out : (outside h.large (wordLen p) a).val =
        (if a.val < wordLen p then 1 else 0) := by unfold outside; split <;> rfl
    simp only [atomCode, aCoord, replyBit, Bool.false_eq_true, ↓reduceIte, eq]
    have fact := oneFlag_eq (outside h.large (wordLen p) a) j i (decide (z a = 1))
    rw [out] at fact
    exact fact

abbrev SignedBit := Bool × Bool

def signedInt (a : SignedBit) : ℤ :=
  if a.1 then (if a.2 then -1 else 1) else 0

def signedMul (a b : SignedBit) : SignedBit :=
  (a.1 && b.1, xor a.2 b.2)

theorem signedMul_eq (a b : SignedBit) :
    signedInt (signedMul a b) = signedInt a * signedInt b := by
  rcases a with ⟨s,t⟩
  rcases b with ⟨c,d⟩
  cases s <;> cases t <;> cases c <;> cases d <;> rfl

theorem signedBit_eq (b : Bool) : signedInt (b, false) = bitInt b := by cases b <;> rfl

end Front
