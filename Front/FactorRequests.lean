import Front.AtomFactor
import Front.ReadSlots

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p : ℕ} (h : Fits p)
  (C : Circuit Boolean.signature p 1) (off : ℕ) (w : List Bool)

def atomQuery (a : Atom p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) : Request :=
  let wire := match a with
    | .wire q => q
    | _ => C.outputs 0
  request wire j i z

def useBit (a : Atom p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) (b : Bool) : ℤ :=
  match a with
  | .wire _ => bitInt b
  | .coord x => single (outside h.large (wordLen p) x) j i (bitInt (decide (z x = 1)))
  | .fixed c => single ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) h.large⟩ j i (bitInt c)

theorem useBit_read (a : Atom p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) :
    useBit h C a j i z (w.getD
      (requestPos ((tableInput C off w).1, atomQuery C a j i z)) false) =
      atomFactor (L := wordLen p) h.large (unpack C off w) a j i z := by
  cases a with
  | wire q => exact congrArg bitInt (request_correct C off w q j i z)
  | coord x => rfl
  | fixed b => rfl

end Front
