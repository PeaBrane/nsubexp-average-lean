import Front.NodeIndex
import Front.JoinActs

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def pointPositions (m n : ℕ) := pairs (List.range m) (List.range n)

def flatPosition (n : ℕ) (z : ℕ × ℕ) := z.1 * n + z.2

def pointTest {I X : Type} {m n : ℕ} (i : I ≃ Fin m) (c : X ≃ Fin n)
    (x : Points I X) (z : ℕ × ℕ) : Bool :=
  if hi : z.1 < m then
    if hc : z.2 < n then decide (x (i.symm ⟨z.1,hi⟩) (c.symm ⟨z.2,hc⟩) = 1)
    else false
  else false

def pointLabel {I X : Type} {m n : ℕ} (i : I ≃ Fin m) (c : X ≃ Fin n) (x : Points I X) :=
  ((pointPositions m n).filter (pointTest i c x)).map (flatPosition n)

abbrev DecodeInput := (ℕ × ℕ) × (ℕ × SubsetLabel × TermLabel)
def encDecode := encProd (encProd encNat encNat)
  (encProd encNat (encProd encSubsetLabel encTermLabel))

/-- The fields are the prefix and suffix lengths, the outer group number,
the child point and the numbered selector's orientation. -/
def decodedBit (z : DecodeInput) (y : ℕ × ℕ) : Bool :=
  let q := z.1.1
  let l := z.1.2
  let i := y.1
  let j := y.2
  if j < q then
    if i = 0 then z.2.2.2.1.testBit j
    else z.2.1.testBit ((i-1)*q+j)
  else
    let t := j-q
    let flip := i.testBit 0 != decide (t ∈ z.2.2.2.2)
    decide ((i >>> 1) * (l*2) + copyIndex t flip ∈ z.2.2.1)

def decodedLabel (m n : ℕ) (z : DecodeInput) :=
  ((pointPositions m n).filter (decodedBit z)).map (flatPosition n)

end Front
