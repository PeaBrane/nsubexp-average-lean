import Front.QueryTime

/-! A short record for one base factor, without the circuit or tape. -/
namespace Front
open Cslib Cslib.Encoding Cslib.Circuits SumsOfProducts Turing.MultiTapeTM

abbrev FactorSlot := (ℕ × ℕ) × (NumberedKey × NumberedKey) × List Bool × List Bool

def encSlot : FactorSlot ↪ List Bool :=
  encProd (encProd encUnary encUnary)
    (encProd (encProd encKey encKey) (encProd encBits encBits))

def issue (x : Metadata × FactorSlot) : Queries :=
  numberedFour x.1.1.1 x.1.2 x.2.1.1 x.2.2.1 x.2.1.2 x.2.2.2.1 x.2.2.2.2

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem issue_time :
    ComputableInPolyTime issue (encProd encMeta encSlot) (encProd encPairReq encPairReq) := by
  have m := fst encMeta encSlot
  have s := snd encMeta encSlot
  unfold encSlot at s
  unfold encMeta at m
  exact numberedFour_time m.fst'.fst' m.snd' s.fst'.fst' s.snd'.fst' s.fst'.snd'
    s.snd'.snd'.fst' s.snd'.snd'.snd'

def responses (v : TableInput) (s : FactorSlot) : Replies := readFour v (issue (v.1, s))

theorem responses_time {xs : TableInput → List FactorSlot} (hx : Batch encSlot xs) :
    Batch (encProd encPairBit encPairBit) (fun v => (xs v).map (responses v)) :=
  hx.four issue_time

variable {p : ℕ} (h : Fits p) (C : Circuit Boolean.signature p 1) (off : ℕ)
  (w : List Bool) (r : RowIndex C) (u : Extra p)
  (j : ChunkTerm (blockCount p)) (i : Fin (blockCount p)) (x : Words p)

def factorSlot : FactorSlot :=
  (((rowSerial C r).val, i.val), (numberKey j.2.1, numberKey j.2.2),
    boolsOf ((wordEquiv h.words).symm (x,u)), boolsOf j.1)

theorem factorSlot_correct :
    factorResult h C r u j i x (responses (tableInput C off w) (factorSlot h C r u j i x)) =
      chunkFactor h C (unpack C off w) r u j i x := by
  have issued : issue ((tableInput C off w).1, factorSlot h C r u j i x) =
      factorQueries h C r u j i x := numberedFour_eq C h r u j i x
  rw [responses, issued]
  exact factorResult_eq h C off w r u j i x

end Front
