import Front.SkipBlock
import Front.BitNumber

namespace Front
open SumsOfProducts

variable {p K L : ℕ}

def eraseWord (l : List Bool) (i L : ℕ) := l.take (i * L) ++ l.drop (i * L + L)

/-- Removing the block from the bit list preserves the order of the visible coordinates. -/
theorem eraseWord_eq (fit : K * L ≤ p) (i : Fin K) (z : Fin p → 𝔽₂) :
    eraseWord (List.ofFn fun t ↦ decide (z t = 1)) i.val L =
      List.ofFn (fun t ↦ decide (z (skipBlock fit i t).val = 1)) := by
  have top : i.val * L + L ≤ p := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L (show i.val.succ ≤ K from i.isLt)).trans fit
  let f : Fin p → Bool := fun t ↦ decide (z t = 1)
  have hlen : ((List.ofFn f).take (i.val * L)).length = i.val * L :=
    List.length_take_of_le (by rw [List.length_ofFn]; omega)
  change (List.ofFn f).take (i.val * L) ++ (List.ofFn f).drop (i.val * L + L) =
    List.ofFn (fun t ↦ f (skipBlock fit i t).val)
  apply List.ext_getElem
  · rw [List.length_append, hlen, List.length_drop, List.length_ofFn, List.length_ofFn]
    omega
  · intro k _ _
    by_cases hk : k < i.val * L
    · rw [List.getElem_append_left (show k < ((List.ofFn f).take (i.val * L)).length by omega),
        List.getElem_take]
      simp only [List.getElem_ofFn]
      apply congrArg f
      apply Fin.ext
      rw [skipBlock_val, if_pos hk]
    · rw [List.getElem_append_right (show ((List.ofFn f).take (i.val * L)).length ≤ k by omega),
        List.getElem_drop]
      simp only [List.getElem_ofFn]
      apply congrArg f
      apply Fin.ext
      rw [skipBlock_val, if_neg hk]
      simp only [Fin.val_mk]
      omega

end Front
