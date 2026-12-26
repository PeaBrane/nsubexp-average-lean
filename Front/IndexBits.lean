import Front.BitNumber

namespace Front
open SumsOfProducts

theorem bitNumber_bijective (n : ℕ) : Function.Bijective (bitNumber (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨bitNumber_injective n, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem littleBits_testBit (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (littleBits l).testBit i = l[i] := by
  induction l generalizing i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons b l ih =>
    have step : littleBits (b :: l) = (if b then 1 else 0) + 2 * littleBits l := rfl
    rw [step]
    cases i with
    | zero =>
      have low : ((if b then 1 else 0) + 2 * littleBits l) % 2 = (if b then 1 else 0) := by
        split <;> omega
      rw [Nat.testBit_zero, low]
      cases b <;> rfl
    | succ i =>
      have high : ((if b then 1 else 0) + 2 * littleBits l) / 2 = littleBits l := by
        split <;> omega
      rw [Nat.testBit_succ, high]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- Coordinate zero is the least significant bit of the index. -/
theorem bitNumber_testBit {n : ℕ} (z : Fin n → 𝔽₂) (i : Fin n) :
    (bitNumber z).val.testBit i.val = decide (z i = 1) := by
  let l := List.ofFn fun j ↦ decide (z j = 1)
  have hi : i.val < l.length := by simpa only [l, List.length_ofFn] using i.isLt
  refine (littleBits_testBit l i.val hi).trans ?_
  simp only [l, List.getElem_ofFn]

end Front
