import Front.Wires
import Front.GateRank
import Front.Magnitude

namespace Front
open SumsOfProducts
abbrev Visible {p : ℕ} (U : Set (Fin p)) := {i : Fin p // i ∉ U} → 𝔽₂
abbrev Table {p K : ℕ} (B : Fin K → Set (Fin p)) (N : ℕ) :=
  Fin N → (i : Fin K) → Visible (B i) → Bool

variable {p K N : ℕ} {B : Fin K → Set (Fin p)}
def restrictTo (U : Set (Fin p)) (z : Fin p → 𝔽₂) : Visible U := fun i => z i.val

def readTable (g : Table B N) (z : Fin p → 𝔽₂) : ℤ :=
  ∑ j, ∏ i, bitInt (g j i (restrictTo (B i) z))

theorem table_bound (g : Table B N) (z : Fin p → 𝔽₂) : |readTable g z| ≤ (N : ℤ) :=
  abs_sum_prod_le (fun j i => bitInt (g j i (restrictTo (B i) z))) (fun _ _ => bitInt_bound _)

theorem table_few (g : Table B N) : Few B N (readTable g) := by
  refine ⟨N, le_rfl, fun j i z => bitInt (g j i (restrictTo (B i) z)), ?_, fun _ => rfl⟩
  intro j i x y agree
  have eq : restrictTo (B i) x = restrictTo (B i) y := funext fun t => agree t.val t.property
  exact congrArg bitInt (congrArg (g j i) eq)

end Front
