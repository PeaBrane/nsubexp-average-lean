import Front.CoreReads

/-! A rectangular layout of factor records. Pad every product to K records
and ignore the unused replies. The order is a parameter throughout. -/
namespace Front
open Cslib.Circuits SumsOfProducts

variable {p : ℕ}

abbrev SlotAddress (tree : CoreSchedule p) (C : Circuit Boolean.signature p 1) :=
  RowIndex C × Fixing p × tree.network.Key × Fin (blockCount p)

structure Layout (tree : CoreSchedule p) (C : Circuit Boolean.signature p 1) where
  count : ℕ
  order : Fin count ≃ SlotAddress tree C

theorem layout_exists (tree : CoreSchedule p) (C : Circuit Boolean.signature p 1) :
    Nonempty (Layout tree C) := by
  letI := tree.network.finite
  exact ⟨⟨_, (Fintype.equivFin (SlotAddress tree C)).symm⟩⟩

namespace Layout

variable {tree : CoreSchedule p} {C : Circuit Boolean.signature p 1} (e : Layout tree C)
    (h : Fits p) (off : ℕ) (w : List Bool)

def pad : FactorSlot := ((0,0), ((0,0,0),(0,0,0)), [], [])

def entry (a : SlotAddress tree C) : FactorSlot :=
  (coreReads tree h C a.1 a.2.1 a.2.2.1).slots.getD a.2.2.2.val pad

def stream : List FactorSlot := List.ofFn fun i => entry h (e.order i)

theorem count_eq :
    e.count = (p + C.size + 1) * (Fintype.card (Fixing p) * tree.inputs * blockCount p) := by
  letI := tree.network.finite
  have rows : Fintype.card (RowIndex C) = p + C.size + 1 :=
    (Fintype.card_congr (Equiv.ofBijective _ (rowSerial_bijective C))).trans (Fintype.card_fin _)
  rw [← Fintype.card_fin e.count, Fintype.card_congr e.order]
  unfold SlotAddress
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, rows, Fintype.card_fin, ← tree.network_size,
    mul_assoc (Fintype.card (Extra p) * Fintype.card (RestWords p))]
  rfl

theorem stream_length :
    (e.stream h).length ≤ (tableVolume (tableInput C off w) + 1) *
      (tableWidth (tableInput C off w) + 2)^5 := by
  let W := tableWidth (tableInput C off w) + 2
  have small : blockCount p ≤ W := by
    have := rowWidth C off w
    have := h.fit
    dsimp [W]
    nlinarith
  have rows : p + C.size + 1 ≤ W := by
    dsimp [W]
    have := rowWidth C off w
    omega
  have vol : 2 ^ shaved p ≤ tableVolume (tableInput C off w) + 1 :=
    Nat.le_succ_of_le (Nat.le_add_left _ _)
  rw [stream, List.length_ofFn, e.count_eq]
  refine (Nat.mul_le_mul rows (Nat.mul_le_mul_right _ (core_inputs tree h))).trans ?_
  calc
    _ = 2 ^ shaved p * (W * blockCount p ^ 4) := by ring
    _ ≤ (tableVolume (tableInput C off w) + 1) * (W * W ^ 4) :=
      Nat.mul_le_mul vol (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _))
    _ = _ := by change _ = _ * W^5; ring

theorem entry_width (a : SlotAddress tree C) :
    (encSlot (entry h a)).length ≤ 32 * (tableWidth (tableInput C off w) + 2) := by
  unfold entry
  rw [List.getD_eq_getElem?_getD]
  cases hget : (coreReads tree h C a.1 a.2.1 a.2.2.1).slots[a.2.2.2.val]? with
  | none =>
    have pad_le : (encSlot pad).length ≤ 64 := by decide
    exact pad_le.trans (by omega)
  | some s =>
    exact coreReads_width tree h C a.1 a.2.1 off w a.2.2.1 s
      (List.mem_of_getElem? hget)

theorem stream_width (s : FactorSlot) (mem : s ∈ e.stream h) :
    (encSlot s).length ≤ 32 * (tableWidth (tableInput C off w) + 2) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  exact entry_width h off w (e.order i)

end Layout
end Front
