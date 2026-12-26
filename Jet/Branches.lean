import Jet.Diagonal
import Jet.Certificate
import Jet.Reindex

/-! Semantics of the two certificate branches. The verifier needs only the
listed claims at the queried points and the explicit accepted table. -/
namespace Jet.Chain
open Cslib MCSP Cslib.Complexity Cslib.Complexity.DepthPreservingBFNW.Internal

variable {s w u : ℕ} {V : Type} [DecidableEq V]

def RootBit (W : Tester) (h d : ℕ) (hw : w ≠ 0) (sites : Fin (s+1) ↪ BinaryField w)
    (q : PrenexCNF) (bit : Bool) : Prop :=
  ∃ T claim, Passes W h hw sites (last q) (stages q) (stages q).length d T claim
    (embed (fun _ => false)) ∧ reports q claim bit

def EvenAccept (W : Tester) (h d : ℕ) (hw : w ≠ 0) (sites : Fin (s+1) ↪ BinaryField w)
    (r : List Bool → PrenexCNF) (b e pad : ℕ)
    (x : BitString (bfnwNg (3 * (b+1)) (2^e) + pad)) : Prop :=
  ∃ T : List Bool, T.length = 2 ^ (3 * (b+1)) ∧
    (∀ z : List Bool, z.length = 3 * (b+1) →
      RootBit W h d hw sites (r (paddedAddress b z)) (tableValue T z)) ∧
    amplified e pad (tableFunction (3 * (b+1)) T) x = true

def oddArity (u w s e : ℕ) := Odd.reps w s (2^e) * (u*w+w)

noncomputable def query (hw : w ≠ 0) (idx : Fin u ≃ V) (s e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) (i : Fin (Odd.reps w s (2^e))) :
    Point V (BinaryField w) :=
  let block : BitString (u*w+w) := BitString.block (fun j => x (Fin.castAdd pad j)) i
  let point := (BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
    (fun j : Fin (u*w) => block (Fin.castAdd w j))
  point ∘ idx.symm

noncomputable def oddOutput (hw : w ≠ 0) (idx : Fin u ≃ V) (s e pad : ℕ)
    (P : Fn V (BinaryField w)) : BooleanFunction (oddArity u w s e + pad) :=
  padded pad (Odd.amp s (2^e) hw (pull idx P))

def OddAccept (W : Tester) (h d : ℕ) (hw : w ≠ 0) (sites : Fin (s+1) ↪ BinaryField w)
    (idx : Fin u ≃ V) (f : Fn V (BinaryField w)) (ops : List (Stage V)) (m e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) : Prop :=
  ∃ T claim, (∀ i : Fin (Odd.reps w s (2^e)),
    Passes W h hw sites f ops m d T claim (query hw idx s e pad x i)) ∧
      oddOutput hw idx s e pad (claim m) x = true

def Fits (hw : w ≠ 0) (f : Fn V (BinaryField w)) (ops : List (Stage V)) (m d : ℕ) :=
  ∀ j ≤ m, LocalDepth hw (truth f ops j) d

def SmallTest (W : Tester) (h w s m d D : ℕ) :=
  testCost w s m d + reconCost (W.bits h) (m*w) ≤ D

end Jet.Chain
