import Jet.Pack
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.PaddedTable

namespace Jet
open Cslib Cslib.Circuits Cslib.Circuits.Boolean MCSP SuccinctVerifier

/-- Recover the proposed assignment from the initial coordinates, tag zero. -/
def assignment (S : Front.Source) (x T : List Bool) :=
  restrictPad (S.r x) (tableFunction (width S x.length) T)

/-- The bit predicted by the tagged representation. The wire index and its
input are read from the address; only the assignment slice uses the table. -/
def expected (S : Front.Source) (x T z : List Bool) : Bool :=
  let t := BitString.boundedBinaryValue T.length (z.drop (S.width x)).reverse
  if t = 0 then
    tableValue T (z.take (S.r x) ++ List.replicate (width S x.length - S.r x) false)
  else if t - 1 < S.q x + (S.D x).code.1.length then
    evalOutput (z.take (S.q x)) (S.D x).code.1 (t - 1)
  else false

def testEntries (S : Front.Source) (x T : List Bool) : Bool :=
  (BitString.enumList (min (width S x.length) (Nat.log 2 T.length + 2))).all
    (fun z => tableValue T z == expected S x T z)

def testClauses (S : Front.Source) (x T : List Bool) : Bool :=
  (BitString.enumList (min (S.q x) (Nat.log 2 T.length + 2))).all
    (clauseSatPad (S.D x).code (S.r x) (width S x.length) T)

def check (S : Front.Source) (x T : List Bool) : Bool :=
  testEntries S x T && testClauses S x T

end Jet
