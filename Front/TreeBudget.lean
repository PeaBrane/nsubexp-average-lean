import Front.GroupBudget

namespace Front

def widthFactor (d : ℕ) := 12 * 5^d
def depthLimit (D d : ℕ) := 4^d * (rankDepth (D+1) + 3 + (3*D+1))

variable {I X J : Type}

/-- A bounded implementation. The key order will also index the input template. -/
def Network.BoundedRows (N : Network I X J) (D d : ℕ) (cs : RowCode) {n k : ℕ}
    (i : N.Key ≃ Fin n) (x : Points I X ≃ Fin k) : Prop :=
  cs.length ≤ depthLimit D d ∧ FitsRows n k (widthFactor d*k) cs ∧ N.Implements cs i x

def Network.HasRows (N : Network I X J) (D d : ℕ) : Prop :=
  ∃ (cs : RowCode) (n : ℕ) (i : N.Key ≃ Fin n) (x : Points I X ≃ Fin (Nat.card (Points I X))),
    N.BoundedRows D d cs i x

end Front
