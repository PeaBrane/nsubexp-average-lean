import Jet.PolynomialCheck
import Jet.LocalCertificate
import Jet.Protocol

/-! Common encodings for field points, circuit tuples and instructions. -/
namespace Jet.Chain
open Cslib Turing.MultiTapeTM

abbrev Words := List (List Bool)
abbrev Bundles := List Words
abbrev Instructions := List (ℕ × ℕ)

abbrev encWords := encList encBits
abbrev encBundles := encList encWords
abbrev encInstructions := encList (encProd encUnary encUnary)

def opCode : Op → ℕ
  | .ex => 0
  | .all => 1
  | .lin => 2

def instructions {V : Type} {u : ℕ} (idx : Fin u ≃ V) (ops : List (Stage V)) :
    Instructions :=
  ops.map fun p => (opCode p.1, (idx.symm p.2).val)

noncomputable def vec {V : Type} {u w : ℕ} (hw : w ≠ 0) (idx : Fin u ≃ V)
    (x : Point V (BinaryField w)) : Words :=
  List.ofFn fun i => fieldWord hw (x (idx i))

end Jet.Chain
