import Front.Fit
import Front.Decoder
import Front.Fast

/-! Uniform polynomial bounds on checker inputs and wires at the original input length. -/

namespace Front.Source

open Cslib Cslib.Circuits

variable (S : Source)

theorem width_count : ∃ d : ℕ, ∀ x : List Bool, S.width x ≤ (x.length + 2) ^ d := by
  let n : List Bool → ℕ := List.length
  have hn : Narrow n n := ⟨1, fun x ↦ by rw [pow_one]; exact Nat.le_add_right _ _⟩
  change Narrow n S.width
  refine (hn.add ((Narrow.const n S.c).mul (hn.add (Narrow.two n)))).mono fun x ↦ ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left S.c (Nat.log_le_self 2 (x.length + 2))) _

theorem wire_count (s : Polynomial ℕ) :
    ∃ d : ℕ, ∀ x : List Bool, ∀ W : Circuit Boolean.signature (S.r x) 1,
      W.size ≤ s.eval x.length → S.width x + (S.checker x W).size ≤ (x.length + 2) ^ d := by
  let n : List Bool → ℕ := List.length
  have hw : Narrow n S.width := S.width_count
  obtain ⟨t, ht, budget⟩ := S.combined_budget s
  obtain ⟨c, d, hp⟩ := polynomiallyBounded_iff_le.mp ht
  have hsize : Narrow n (fun x ↦ t (S.width x)) :=
    ((Narrow.const n c).mul ((hw.add (Narrow.one n)).pow d)).mono fun x ↦ hp (S.width x)
  obtain ⟨k, hk⟩ := hw.add hsize
  refine ⟨k, fun x W hW ↦ ?_⟩
  rw [S.checker_size]
  have small : (S.D x).size + 3 * W.size + 17 ≤ t (S.width x) :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hW) _) 17).trans (budget x)
  exact (Nat.add_le_add_left small _).trans (hk x)

end Front.Source
