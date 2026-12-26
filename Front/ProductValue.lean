import Front.OrderedProducts

namespace Front
open Cslib.Circuits SumsOfProducts

theorem productReplies_get (v : TableInput) (ss : List FactorSlot) {j : ℕ}
    (hj : j < productCount v.1.1.1 ss.length) :
    (productReplies v ss).getD j (false,false) =
      ((productCells v ss).getD (firstSlot v.1.1.1 j) noCell).2 := by
  have valid : j < (List.range (productCount v.1.1.1 ss.length)).length := by simpa using hj
  rw [productReplies, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem valid, List.getElem_range]
  rfl

theorem slot_stride (p n row key fixing i : ℕ) :
    replyOffset p n row key 0 fixing + i * 2 ^ freeBits p =
      replyOffset p n row key i fixing := by
  unfold replyOffset
  ring

variable {p n : ℕ} {tree : CoreSchedule p} (keys : tree.network.Key ≃ Fin n)
  (h : Fits p) (C : Circuit Boolean.signature p 1) (r : RowIndex C) (u : Fixing p)
  (k : tree.network.Key) (off : ℕ) (w : List Bool) {R : Type} [CommRing R]

theorem product_value :
    (signedInt ((productReplies (tableInput C off w) ((rowLayout keys C).stream h)).getD
      (productIndex p n (rowSerial C r).val (keys k).val (freeNumber p u).val)
      (false,false)) : R) =
    (coreReads tree h C r u k).eval
      (fun s => (signedInt (evaluateSlot (tableInput C off w) s) : R)) := by
  let ys := maskedValues (tableInput C off w) ((rowLayout keys C).stream h)
  let start := replyOffset p n (rowSerial C r).val (keys k).val 0 (freeNumber p u).val
  have room : ∀ i < blockCount p, start + i * 2 ^ freeBits p < ys.length := by
    intro i hi
    unfold ys start
    rw [slot_stride, maskedValues_length]
    exact replyOffset_lt keys h C r u k ⟨i,hi⟩
  have pos : 0 < blockCount p := (by decide : 0 < 2).trans_le h.large
  have short := coreReads_length tree h C r u k
  have valid := productIndex_lt (p := p) (rowSerial C r) (keys k) (freeNumber p u)
  rw [← packed_count keys h C] at valid
  rw [productReplies_get _ _ valid]
  change (signedInt ((multiplyCells (Nat.log 2 p / 64) (2 ^ freeBits p) (indexCells ys)).getD
    (firstSlot p (productIndex p n (rowSerial C r).val (keys k).val (freeNumber p u).val))
    noCell).2 : R) = _
  rw [firstSlot_eq, multiplyCells_value _ _ ys start room, Finset.prod_range,
    ← ReadProduct.finish_eq _ short, finish_padded _ pos (coreReads_nonempty tree h C r u k) short]
  apply Finset.prod_congr rfl
  intro i _
  unfold start
  rw [slot_stride]
  exact marked_entry keys h C r u k i off w

end Front
