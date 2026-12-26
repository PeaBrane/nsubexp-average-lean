import Front.JoinProgram
import Front.ShuffleLabels

namespace Front

variable {P : Type} {k : ℕ} (x y z : P ≃ Fin k) (v : P → SubsetLabel)

def siblings (n b d : ℕ) (cs ds zs : RowCode) : Siblings :=
  (((n,serial x v),cs), ((b,serial y v),ds), ((d,serial z v),zs))

variable {X : Type} {m t : ℕ} (S : Finset (Finset X))
  (f : Finset X ≃ Fin m) (p : ↥S ≃ Fin t) (u : Finset X → SubsetLabel)

theorem siblingRows_eq (n b d : ℕ) (cs ds zs : RowCode) :
    siblingRows (serial f u) (serial p (fun s => u s.val)) (siblings x y z v n b d cs ds zs) =
      branchRows m t k b d cs ds zs ++ shuffleRows (tableData S f p x y z u v) := by
  simp only [siblingRows, siblings, serial_length, tableData]

def localRows (n b d : ℕ) (cs ds zs ranks : RowCode) :=
  (branchRows m t k b d cs ds zs ++ shuffleRows (tableData S f p x y z u v)) ++ repeatRows k ranks

def FitsRows (n k w : ℕ) (cs : RowCode) := n ≤ w ∧ k ≤ w ∧ RowWidth w cs

def groupWidth (m t k w u v : ℕ) := max (m*w + m*u + t*v) (k*(6*m))

end Front
