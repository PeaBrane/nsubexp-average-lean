import Front.ReplyOffsets

namespace Front
open SumsOfProducts

def productIndex (p n row key fixing : ℕ) := (row * n + key) * 2 ^ freeBits p + fixing

def firstSlot (p j : ℕ) :=
  (j >>> freeBits p) * blockCount p * 2 ^ freeBits p + j % 2 ^ freeBits p

private theorem index_parts {n : ℕ} (k : ℕ) (t : Fin n) :
    (k * n + t.val) / n = k ∧ (k * n + t.val) % n = t.val := by
  let a := Equiv.refl (Fin (k + 1))
  let b := Equiv.refl (Fin n)
  let r : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have q := productOrder_fst a b ((productOrder a b).symm (r, t))
  have s := productOrder_snd a b ((productOrder a b).symm (r, t))
  rw [Equiv.apply_symm_apply, productOrder_index] at q s
  exact ⟨q.symm, s.symm⟩

theorem firstSlot_eq (p n row key : ℕ) (fixing : Fin (2 ^ freeBits p)) :
    firstSlot p (productIndex p n row key fixing.val) = replyOffset p n row key 0 fixing.val := by
  obtain ⟨hq, hr⟩ := index_parts (row * n + key) fixing
  rw [firstSlot, productIndex, Nat.shiftRight_eq_div_pow, hq, hr, replyOffset, Nat.add_zero]

theorem slot_number (p n row key : ℕ) (slot : Fin (blockCount p))
    (fixing : Fin (2 ^ freeBits p)) :
    (replyOffset p n row key slot.val fixing.val >>> freeBits p) % blockCount p = slot.val := by
  rw [replyOffset, Nat.shiftRight_eq_div_pow,
    (index_parts ((row * n + key) * blockCount p + slot.val) fixing).1]
  exact (index_parts (row * n + key) slot).2

theorem productIndex_lt {p n rows : ℕ} (row : Fin rows) (key : Fin n)
    (fixing : Fin (2 ^ freeBits p)) :
    productIndex p n row.val key.val fixing.val < rows * n * 2 ^ freeBits p := by
  have hrow := Nat.mul_le_mul_right n (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at hrow
  have hkey : (row.val * n + key.val).succ ≤ rows * n := by omega
  have hbound := Nat.mul_le_mul_right (2 ^ freeBits p) hkey
  rw [Nat.succ_mul] at hbound
  unfold productIndex
  omega

end Front
