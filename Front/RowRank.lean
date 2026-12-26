import Front.Rows
import Front.Coord
import Front.Charge

namespace Front
open Cslib.Circuits SumsOfProducts

def toBool {p : ℕ} (z : Fin p → 𝔽₂) (i : Fin p) := decide (z i = 1)

theorem onto_bool {p : ℕ} : Function.Surjective (toBool (p := p)) := by
  intro x
  refine ⟨fun i => if x i then 1 else 0, ?_⟩
  funext i
  cases h : x i <;> simp [toBool, h]

variable {p K m : ℕ} {B : Fin K → Set (Fin p)}
    (C : Circuit Boolean.signature p m) (v : (Fin p → 𝔽₂) → Wire p C.size → ℤ)

theorem row_rank {N : ℕ} (hK : 2 ≤ K) (hB : DisjointBlocks B) (hN : 1 ≤ N)
    (hv : ∀ w, Few B N (fun z => v z w)) (i : RowIndex C) :
    Few B (4 * N ^ 2) (fun z => rowError C (toBool z) (v z) i) := by
  have hn : N ≤ N ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hN
  rcases i with i | (g | o)
  · exact ((hv (.input i)).sub (coord_rank hK hB i) (by omega)).mono (by omega)
  · have gate := gate_rank (by omega : 0 < K) hN (C.program.lines g).op
      (fun j z => v z ((C.program.lines g).wires j))
      (B := B) (fun j => hv _)
    exact ((hv (.gate g)).sub gate (by omega)).mono (by omega)
  · exact (hv (C.outputs o)).mono (by omega)

theorem row_square_rank (hK : 2 ≤ K) (hB : DisjointBlocks B)
    (hv : ∀ w, Few B (2 ^ (K ^ 2)) (fun z => v z w)) (i : RowIndex C) :
    Few B (2 ^ (5 * K ^ 2)) (fun z => rowError C (toBool z) (v z) i ^ 2) :=
  square_rank hK (row_rank C v hK hB Nat.one_le_two_pow hv i)

end Front
