import Front.MergeData
import Front.ReadSubst
import Front.RowCodeSize

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev RawSlot := ℕ × ℕ × SubsetLabel
abbrev RawProduct := Bool × List RawSlot
abbrev RawTable := List RawProduct
abbrev Result := ChildCode × RawTable

def encRawSlot := encProd encNat (encProd encNat encSubsetLabel)
def encRawProduct := encProd encBool (encList encRawSlot)
def encRawTable := encList encRawProduct
def encResult := encProd encChildCode encRawTable

def rawRequest {I X J : Type} {b n t : ℕ}
    (i : I ≃ Fin b) (c : X ≃ Fin n) (e : J ≃ Fin t) : Factors I X J RawSlot :=
  fun j u z => ((e j).val,(i u).val,pointLabel i c z)

/-- True denotes a mask. No unmasked product, even an empty one, is identified with it. -/
def encodeReads : ReadProduct RawSlot → RawProduct
  | .masked => (true,[])
  | .reads xs => (false,xs)

def rawLeaf (z : LeafData) : RawTable :=
  (tabulateLeaf z).1.1.map fun t => (false,[(t.1,0,t.2)])

def rawFlatten (masked : Bool) (xs : List RawProduct) : RawProduct :=
  if masked || xs.any Prod.fst then (true,[]) else (false,xs.flatMap Prod.snd)

def rawExpand (f : RawSlot → RawProduct) (v : RawProduct) :=
  rawFlatten v.1 (v.2.map f)

def rawSerial {I X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    {d a n m : ℕ} {U : J → Finset X} (tree : Schedule d I X J U) (i : I ≃ Fin (2^d))
    (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) (keys : tree.network.Key ≃ Fin m) : RawTable :=
  serial keys (fun k => encodeReads (tree.requests (rawRequest i c e) k))

def labelLimit (p : ℕ) := p * (2 * (p + 1) + 1)
def childLimit (p N B : ℕ) :=
  2 * (2 * (B*N) + 1 + N * (2 * labelLimit p + 1)) + 1 + rowCodeBound B (B*N)
def slotLimit (p : ℕ) := 2 * (p+1) + 1 + (2 * (p+1) + 1 + labelLimit p)
def rawLimit (p N B : ℕ) := B*N * (2 * (3 + p * (2 * slotLimit p + 1)) + 1)
def resultLimit (p N B : ℕ) := 2 * childLimit p N B + 1 + rawLimit p N B

end Front
