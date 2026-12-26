import Front.Exact
import Front.Capacity
import Front.Chunk

namespace Front
open SumsOfProducts Filter

abbrev BitIndex (p : ℕ) := Cell (layoutAt p) (2 ^ (blockCount p ^ 2))

theorem cell_saving :
    ∀ᶠ p : ℕ in atTop, Nat.card (BitIndex p) ≤ 2 ^ (p - (blockCount p)^2) := by
  filter_upwards [enough_coordinates, tendsto_blockCount.eventually (eventually_ge_atTop 1)]
    with p hp pos
  let k := blockCount p
  let L := p / (2 * k)
  have h : k ≤ k^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left k pos
  have big : 5 * k^2 ≤ L :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2^16 * k^11 by
      have : 1 ≤ k := pos
      positivity)).trans hp
  have low : L ≤ p := Nat.div_le_self _ _
  unfold BitIndex
  rw [cells (layoutAt_spec p).2]
  calc
    _ ≤ 2 ^ (k ^ 2) * (2 ^ k * 2 ^ (p - L)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    _ = 2 ^ (k ^ 2 + (k + (p - L))) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (p - k ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Even polynomially many independent bit tables fit inside the one short guess. -/
theorem Source.tables_fit (S : Source) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : List Bool, x.length = n →
      Nat.card (BitIndex (S.width x)) * (n + 2)^d ≤ certBits n := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp cell_saving
  filter_upwards [slice_budget S.c d, eventually_ge_atTop m] with n hn large
  rintro x rfl
  exact (Nat.mul_le_mul_right _ (hm _ (large.trans (S.length_le x)))).trans
    (hn _ (S.length_le x) le_rfl)

end Front
