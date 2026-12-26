import Front.Expansion
import Front.Local

namespace Front

open Cslib.Circuits SumsOfProducts

/-- A sum of at most `N` products, each factor ignoring its designated block. -/
def Few {p K : ℕ} (B : Fin K → Set (Fin p)) (N : ℕ) (f : (Fin p → 𝔽₂) → ℤ) : Prop :=
  ∃ j ≤ N, Factored B j f

variable {p K N M : ℕ} {B : Fin K → Set (Fin p)} {f g : (Fin p → 𝔽₂) → ℤ}

namespace Few

theorem mono (hf : Few B N f) (h : N ≤ M) : Few B M f := by
  obtain ⟨j, hj, a⟩ := hf
  exact ⟨j, hj.trans h, a⟩

theorem const (hK : 0 < K) (c : ℤ) : Few B 1 (fun _ ↦ c) :=
  ⟨1, le_rfl, Factored.const hK c⟩

theorem add (hf : Few B N f) (hg : Few B M g) : Few B (N + M) (fun z ↦ f z + g z) := by
  obtain ⟨i, hi, a⟩ := hf
  obtain ⟨j, hj, b⟩ := hg
  exact ⟨i + j, Nat.add_le_add hi hj, a.add b⟩

theorem sub (hf : Few B N f) (hg : Few B M g) (hK : 0 < K) :
    Few B (N + M) (fun z ↦ f z - g z) := by
  obtain ⟨i, hi, a⟩ := hf
  obtain ⟨j, hj, b⟩ := hg
  exact ⟨i + j, Nat.add_le_add hi hj, a.sub b hK⟩

theorem mul (hf : Few B N f) (hg : Few B M g) : Few B (N * M) (fun z ↦ f z * g z) := by
  obtain ⟨i, hi, a⟩ := hf
  obtain ⟨j, hj, b⟩ := hg
  exact ⟨i * j, Nat.mul_le_mul hi hj, a.mul b⟩

end Few

/-- The disjunction polynomial has the largest bound, `N + N + N * N`. -/
theorem gate_rank (hK : 0 < K) (hN : 1 ≤ N) (o : Boolean.Op)
    (x : Fin (Boolean.signature.Arity o) → (Fin p → 𝔽₂) → ℤ) (hx : ∀ i, Few B N (x i)) :
    Few B (3 * N ^ 2) (fun z ↦ wireOp o (fun i ↦ x i z)) := by
  have hs : N ≤ N * N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hN
  rw [pow_two]
  cases o with
  | const b => exact (Few.const (B := B) hK (bitInt b)).mono (by omega)
  | not => exact ((Few.const (B := B) hK 1).sub (hx 0) hK).mono (by omega)
  | and => exact ((hx 0).mul (hx 1)).mono (by omega)
  | or => exact (((hx 0).add (hx 1)).sub ((hx 0).mul (hx 1)) hK).mono (by omega)

end Front
