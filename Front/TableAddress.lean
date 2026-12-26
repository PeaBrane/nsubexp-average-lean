import Front.TableInput
import Front.Offset
import Front.DropView
import Front.LittleTime

namespace Front
open Cslib Cslib.Encoding Cslib.Circuits Turing.MultiTapeTM SumsOfProducts

/-- Wire number and summand in binary, block index in unary and a bit vector. -/
abbrev Request := (ℕ × ℕ) × ℕ × List Bool
def encRequest : Request ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encUnary encBits)

def requestPos (a : Metadata × Request) : ℕ :=
  let p := a.1.1.1
  let i := a.2.2.1
  address p a.1.1.2 a.2.1.1 a.2.1.2 i
    (littleBits (eraseWord a.2.2.2 i (wordLen p)))

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem requestPos_time :
    ComputableInPolyTime requestPos (encProd encMeta encRequest) encNat := by
  have sizes := (fst encMeta encRequest).fst'
  have req := snd encMeta encRequest
  have z := req.snd'.snd'
  have i := req.snd'.fst'
  have L := wordLen_time.comp sizes.fst'
  have atBlock := unary_mul' i L
  have cut := bitsAppend (bitsTakeWithInput z atBlock)
    (bitsDropWithInput z (unary_add' atBlock L))
  exact address_time sizes.fst' sizes.snd' req.fst'.fst' req.fst'.snd' i
    (littleBits_time.comp cut)

def request {p g : ℕ} (wire : Wire p g) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) : Request :=
  (((wireSerial wire).val, j.val), i.val, List.ofFn fun t => decide (z t = 1))

theorem request_correct {p : ℕ} (C : Circuit Boolean.signature p 1)
    (off : ℕ) (w : List Bool) (wire : Wire p C.size) (j : Fin (2 ^ (blockCount p ^ 2)))
    (i : Fin (blockCount p)) (z : Fin p → 𝔽₂) :
    w.getD (requestPos ((tableInput C off w).1, request wire j i z)) false =
      unpack C off w wire j i (restrictTo (layoutAt p i) z) := by
  simp only [requestPos, tableInput, request, eraseWord_eq (layout_room p) i z]
  rfl

end Front
