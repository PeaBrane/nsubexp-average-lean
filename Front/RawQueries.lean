import Front.RawTerm
import Front.FactorReads
import Front.AppendBits
import Front.BatchApply

namespace Front
open Cslib.Circuits SumsOfProducts

def numberedQuery (code : Raw) (t : AtomCode) (j i : ℕ) (z : List Bool) : Request :=
  (((if t.1 then t.2.2.2 else rawOut code 0), j), i, z)

abbrev NumberedKey := Fin 4 × ℕ × ℕ

def numberedRow (p : ℕ) (code : Raw) (r : ℕ) (k : NumberedKey) (i : ℕ) (z : List Bool) :
    Request × Request :=
  let t := rowCode p code r k.1
  (numberedQuery code t.2.1 k.2.1 i z, numberedQuery code t.2.2 k.2.2 i z)

def numberedFour (p : ℕ) (code : Raw) (r : ℕ) (k : NumberedKey × NumberedKey)
    (i : ℕ) (pre suf : List Bool) : Queries :=
  (numberedRow p code r k.1 i (pre ++ suf), numberedRow p code r k.2 i (pre ++ suf))

variable {p : ℕ} (C : Circuit Boolean.signature p 1)

def numberKey (k : RowKey p) : NumberedKey := (k.1, k.2.1.val, k.2.2.val)

theorem numberedQuery_eq (t : Atom p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) :
    numberedQuery C.code (atomCode t) j.val i.val (boolsOf z) = atomQuery C t j i z := by
  have out : rawOut C.code 0 = (wireSerial (C.outputs 0)).val := rawOut_code C 0
  cases t <;> simp only [numberedQuery, atomCode, aWire, aCoord, aFixed, out] <;> rfl

theorem numberedRow_eq (r : RowIndex C) (k : RowKey p)
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) :
    numberedRow p C.code (rowSerial C r).val (numberKey k) i.val (boolsOf z) =
      rowQueries C r k i z := by
  simp only [numberedRow, numberKey, rowCode_eq, termCode, numberedQuery_eq, rowQueries]

theorem numberedFour_eq (h : Fits p) (r : RowIndex C) (u : Extra p)
    (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) (x : Words p) :
    numberedFour p C.code (rowSerial C r).val (numberKey j.2.1, numberKey j.2.2) i.val
      (boolsOf ((wordEquiv h.words).symm (x,u))) (boolsOf j.1) =
      factorQueries h C r u j i x := by
  unfold numberedFour
  have eq : boolsOf ((wordEquiv h.words).symm (x,u)) ++ boolsOf j.1 =
      boolsOf (factorPoint h u j x) :=
    (boolsOf_split h.fit ((wordEquiv h.words).symm (x,u)) j.1).symm
  rw [eq]
  exact congrArg₂ Prod.mk (numberedRow_eq C r j.2.1 i (factorPoint h u j x))
    (numberedRow_eq C r j.2.2 i (factorPoint h u j x))

end Front
