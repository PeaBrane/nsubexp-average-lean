import Front.ProductTime
import Front.DetectPadding
import Front.StrideWindow

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p n : ℕ} {tree : CoreSchedule p} (keys : tree.network.Key ≃ Fin n)
  (h : Fits p) (C : Circuit Boolean.signature p 1) (r : RowIndex C) (u : Fixing p)
  (k : tree.network.Key) (i : Fin (blockCount p))

noncomputable def rowLayout : Layout tree C :=
  orderedLayout (rowOrder (tree := tree) C keys)

theorem rowLayout_offset :
    ((rowLayout keys C).order.symm (r,u,k,i)).val =
      replyOffset p n (rowSerial C r).val (keys k).val i.val (freeNumber p u).val := by
  change ((productOrder (rowOrder (tree := tree) C keys) (freeNumber p)).symm
    ((r,k,i),u)).val = _
  rw [productOrder_index, rowOrder_index]
  rfl

theorem replyOffset_lt :
    replyOffset p n (rowSerial C r).val (keys k).val i.val (freeNumber p u).val <
      ((rowLayout keys C).stream h).length := by
  rw [← rowLayout_offset, Layout.stream, List.length_ofFn]
  exact Fin.isLt _

theorem replyOffset_get :
    ((rowLayout keys C).stream h).getD
      (replyOffset p n (rowSerial C r).val (keys k).val i.val (freeNumber p u).val)
      Layout.pad = Layout.entry h (tree := tree) (C := C) (r,u,k,i) := by
  rw [← rowLayout_offset]
  simp [Layout.stream]

theorem packed_count :
    productCount p ((rowLayout keys C).stream h).length =
      (p + C.size + 1) * n * 2 ^ freeBits p := by
  rw [Layout.stream, List.length_ofFn, productCount, Nat.shiftRight_eq_div_pow]
  change (p + C.size + 1) * (n * blockCount p) * 2 ^ freeBits p / blockCount p = _
  have pos : 0 < blockCount p := (by decide : 0 < 2).trans_le h.large
  rw [show (p + C.size + 1) * (n * blockCount p) * 2 ^ freeBits p =
    (p + C.size + 1) * n * 2 ^ freeBits p * blockCount p by ring]
  exact Nat.mul_div_cancel _ pos

variable (off : ℕ) (w : List Bool) {R : Type} [CommRing R]

theorem marked_entry :
    (signedInt ((maskedValues (tableInput C off w) ((rowLayout keys C).stream h)).getD
      (replyOffset p n (rowSerial C r).val (keys k).val i.val (freeNumber p u).val)
      (false,false)) : R) =
    if i.val < (coreReads tree h C r u k).slots.length then
      (signedInt (evaluateSlot (tableInput C off w)
        (Layout.entry h (tree := tree) (C := C) (r,u,k,i))) : R)
    else if i.val = 0 then 0 else 1 := by
  rw [maskedValues_get _ _ (replyOffset_lt keys h C r u k i)]
  unfold maskedAt
  rw [replyOffset_get]
  simp only [maskSlot, tableInput, entry_used, slot_number]
  by_cases active : i.val < (coreReads tree h C r u k).slots.length
  · simp [active]
  · simp only [if_neg active]
    by_cases zero : i.val = 0
    · simp [zero, signedInt]
    · simp [zero, Nat.pos_of_ne_zero zero, signedInt]

end Front
