import Cslib.Computability.Circuit.Boolean.Basic
import Mathlib.Data.Int.Init

namespace Front

open Cslib.Circuits

/-- Encode false and true as the integers zero and one. -/
def bitInt (b : Bool) : ℤ := if b then 1 else 0

/-- Integer polynomials for the De Morgan gates. -/
def wireOp : Interpretation Boolean.signature ℤ
  | .const b, _ => bitInt b
  | .not, x => 1 - x 0
  | .and, x => x 0 * x 1
  | .or, x => x 0 + x 1 - x 0 * x 1

/-- On Boolean arguments the gate polynomial equals the encoded Boolean output. -/
theorem wireOp_correct (o : Boolean.Op) (x : Fin (Boolean.signature.Arity o) → Bool) :
    wireOp o (fun i ↦ bitInt (x i)) = bitInt (Boolean.interpretation o x) := by
  cases o with
  | const _ => rfl
  | not =>
    change 1 - bitInt (x 0) = bitInt (!(x 0))
    cases x 0 <;> rfl
  | and =>
    change bitInt (x 0) * bitInt (x 1) = bitInt (x 0 && x 1)
    cases x 0 <;> cases x 1 <;> rfl
  | or =>
    change bitInt (x 0) + bitInt (x 1) - bitInt (x 0) * bitInt (x 1) = bitInt (x 0 || x 1)
    cases x 0 <;> cases x 1 <;> rfl

/-- The gate identities give a homomorphism for CSLib's trace transport theorem. -/
def bitIntHom : Homomorphism Boolean.interpretation wireOp where
  map := bitInt
  homomorphic := fun o x ↦ (wireOp_correct o x).symm

end Front
