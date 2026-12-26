import Front.ChunkSchedule

/-! Keep the witness layout fixed. Fix all but a short segment of each word
outside the recursion, and share the segment computation across assignments. -/
namespace Front
open Cslib.Circuits SumsOfProducts Filter

def coreLen (p : ℕ) := 2 ^ 16 * blockCount p ^ 11 * (6 * blockCount p ^ 2)
def coreBits (p : ℕ) := blockCount p * coreLen p

abbrev CoreWords (p : ℕ) := Points (Fin (blockCount p)) (Fin (coreLen p))
abbrev RestWords (p : ℕ) := Points (Fin (blockCount p)) (Fin (wordLen p - coreLen p))

/-- Any fixed polynomial in the size of the short table fits the shaved volume. -/
theorem core_power (d : ℕ) :
    ∀ᶠ p : ℕ in atTop, (2 ^ coreBits p : ℕ) ^ d ≤ 2 ^ shaved p := by
  filter_upwards [tendsto_blockCount.eventually
    (eventually_ge_atTop (2^16 * 6 * d + 1)), eventually_ge_atTop 1] with p hk hp
  let k := blockCount p
  have large : 2^16 * 6 * d + 1 ≤ k := hk
  have pos : 0 < k := by omega
  have scale : k ^ 64 ≤ p := by
    dsimp only [k, blockCount]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ 64)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have room : coreBits p * d + k ^ 2 ≤ p := calc
    _ ≤ coreBits p * d + k ^ 14 :=
      Nat.add_le_add_left (Nat.pow_le_pow_right pos (by decide : 2 ≤ 14)) _
    _ = (2^16 * 6 * d + 1) * k ^ 14 := by
      change k * (2^16 * k^11 * (6 * k^2)) * d + k^14 = _
      ring
    _ ≤ k * k ^ 14 := Nat.mul_le_mul_right _ large
    _ = k ^ 15 := (pow_succ' k 14).symm
    _ ≤ k ^ 64 := Nat.pow_le_pow_right pos (by decide)
    _ ≤ p := scale
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  change coreBits p * d ≤ p - k ^ 2
  omega

variable {p : ℕ} (h : Fits p)

def coreIndex (h : Fits p) :
    Fin (coreLen p) ⊕ Fin (wordLen p - coreLen p) ≃ Fin (wordLen p) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h.room))

def coreSplit (h : Fits p) : Words p ≃ CoreWords p × RestWords p where
  toFun x := (fun i j => x i (coreIndex h (.inl j)), fun i j => x i (coreIndex h (.inr j)))
  invFun z i k := Sum.elim (z.1 i) (z.2 i) ((coreIndex h).symm k)
  left_inv x := by
    funext i k
    obtain ⟨k,rfl⟩ := (coreIndex h).surjective k
    cases k <;> simp
  right_inv z := by
    apply Prod.ext <;> funext i j <;> simp

theorem core_card :
    Fintype.card (CoreWords p) = 2 ^ coreBits p := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, ← pow_mul, mul_comm]
  rfl

theorem core_volume (h : Fits p) :
    Fintype.card (Extra p × RestWords p) * Fintype.card (CoreWords p) = 2 ^ shaved p := by
  rw [Fintype.card_prod, mul_assoc, mul_comm (Fintype.card (RestWords p)),
    ← Fintype.card_prod, ← Fintype.card_congr (coreSplit h), chunk_volume h,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

end Front
