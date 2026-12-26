import Front.ChunkFactor
import Front.FactorRequests

/-! Four Boolean reads determine each base factor, even on arbitrary tapes. -/
namespace Front
open Cslib.Circuits SumsOfProducts

variable {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1)
  (off : ℕ) (w : List Bool) (r : RowIndex C)

abbrev RowKey (p : ℕ) := RowTerm (2 ^ (blockCount p ^ 2))

def rowQueries (j : RowKey p) (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) : Request × Request :=
  let t := rowTerms C r j.1
  (atomQuery C t.left j.2.1 i z, atomQuery C t.right j.2.2 i z)

def rowResult (j : RowKey p) (i : Fin (blockCount p)) (z : Fin p → 𝔽₂)
    (b : Bool × Bool) : ℤ :=
  let t := rowTerms C r j.1
  pointWeight ⟨0, by have := h.large; omega⟩ i t.sign *
    useBit h C t.left j.2.1 i z b.1 * useBit h C t.right j.2.2 i z b.2

def oneRead (input : TableInput) (a : Request) : Bool :=
  input.2.getD (requestPos (input.1, a)) false

theorem rowResult_eq (j : RowKey p) (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) :
    rowResult h C r j i z
      (Prod.map (oneRead (tableInput C off w)) (oneRead (tableInput C off w))
        (rowQueries C r j i z)) =
      rowFactor (L := wordLen p) h.large C (unpack C off w) r j i z := by
  simp only [rowResult, Prod.map, rowQueries]
  have bit (a : Atom p C.size) (k : Fin (2 ^ (blockCount p ^ 2))) :
      useBit h C a k i z (oneRead (tableInput C off w) (atomQuery C a k i z)) =
        atomFactor (L := wordLen p) h.large (unpack C off w) a k i z :=
    useBit_read h C off w a k i z
  rw [bit, bit]
  rfl

variable (u : Extra p) (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) (x : Words p)

def factorPoint : Fin p → 𝔽₂ :=
  (splitBits h.fit).symm ((wordEquiv h.words).symm (x, u), j.1)

def factorQueries : (Request × Request) × (Request × Request) :=
  let z := factorPoint h u j x
  (rowQueries C r j.2.1 i z, rowQueries C r j.2.2 i z)

def factorResult (b : (Bool × Bool) × (Bool × Bool)) : ZMod (modulus C (blockCount p)) :=
  let z := factorPoint h u j x
  (rowResult h C r j.2.1 i z b.1 * rowResult h C r j.2.2 i z b.2 : ℤ)

def readFour (input : TableInput) :=
  let pair := Prod.map (oneRead input) (oneRead input)
  Prod.map pair pair

theorem factorResult_eq :
    factorResult h C r u j i x (readFour (tableInput C off w) (factorQueries h C r u j i x)) =
      chunkFactor h C (unpack C off w) r u j i x := by
  let pair := Prod.map (oneRead (tableInput C off w)) (oneRead (tableInput C off w))
  let z := factorPoint h u j x
  apply congrArg (fun a : ℤ => (a : ZMod (modulus C (blockCount p))))
  change (rowResult h C r j.2.1 i z (pair (rowQueries C r j.2.1 i z)) *
    rowResult h C r j.2.2 i z (pair (rowQueries C r j.2.2 i z)) : ℤ) = _
  unfold pair
  rw [rowResult_eq, rowResult_eq]
  rfl

end Front
