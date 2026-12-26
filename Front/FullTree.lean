import Front.Tree

namespace Front
open SumsOfProducts Cslib.Circuits Filter

/-- At the widths used by the binary source, every contribution has a
decomposition all the way down to one-word leaves. -/
theorem chunk_tree {p m : ℕ} (h : Fits p)
    (C : Circuit Boolean.signature p m) (T : WireTables C (layoutAt p))
    (r : RowIndex C) (u : Extra p) :
    Tree (Nat.log 2 p / 64) (chunkValue h C T r u) := by
  let a := 6 * blockCount p ^ 2
  have ha : 1 ≤ a := by
    have : 2 ≤ blockCount p := h.large
    unfold a
    exact Nat.succ_le_of_lt (by positivity)
  have room : 2 ^ 14 * blockCount p ^ 11 * a ≤ wordLen p :=
    (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (by decide : (2 : ℕ)^14 ≤ 2^16))).trans h.room
  exact Presented.tree _ (chunk_shape h C T r u).initial
    (Fintype.card_fin _) (Fintype.card_fin _) ha room

/-- The maximum per-level output allowance, with a polynomial amount of
extra work for each entry, still fits the short certificate budget. -/
theorem Source.level_fit (S : Source) (c : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x : List Bool, x.length = n →
      let p := S.width x
      ∀ h : Fits p,
        Fintype.card (Extra p) * Fintype.card (Words p) *
          (5 ^ (Nat.log 2 p / 64) * (n + 2)^c) ≤ certBits n := by
  filter_upwards [S.sliced_fit (6+c), eventually_ge_atTop S.c] with n hn hc
  intro x eq p h
  have bound : p ≤ (n + 2) ^ 2 := by
    change x.length + S.c * Nat.log 2 (x.length + 2) ≤ _
    rw [eq]
    have low := Nat.mul_le_mul hc (Nat.log_le_self 2 (n + 2))
    nlinarith
  have k : blockCount p ≤ p :=
    (Nat.le_mul_of_pos_left (blockCount p) (show 0 < blockCount p from lt_of_lt_of_le (by decide : 0 < 2) h.large)).trans
      (by rw [← pow_two]; exact h.fit)
  have exp : 5 ^ (Nat.log 2 p / 64) ≤ (n + 2)^6 :=
    (tree_cost _).trans ((Nat.pow_le_pow_left (k.trans bound) 3).trans_eq (pow_mul _ 2 3).symm)
  rw [chunk_volume h]
  have goal := hn x eq
  rw [pow_add] at goal
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ exp)).trans goal

end Front
