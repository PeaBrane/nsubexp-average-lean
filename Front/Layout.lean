import Front.Bounds

namespace Front

open SumsOfProducts

/-- The half-open interval starting at `i * L`, restricted to the available coordinates. -/
def blocks (p K L : ℕ) (i : Fin K) : Set (Fin p) :=
  {x | i.val * L ≤ x.val ∧ x.val < i.val * L + L}

theorem layout_spec {p K L : ℕ} (fit : K * L ≤ p) :
    DisjointBlocks (blocks p K L) ∧ ∀ i, (blocks p K L i).ncard = L := by
  constructor
  · have sep (i j : Fin K) (h : i < j) : i.val * L + L ≤ j.val * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right L (show i.val.succ ≤ j.val from h)
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro x ⟨li, hi⟩ ⟨lj, hj⟩
    rcases lt_or_gt_of_ne ne with h | h
    · exact hi.not_ge ((sep i j h).trans lj)
    · exact hj.not_ge ((sep j i h).trans li)
  · intro i
    have top : i.val * L + L ≤ p := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right L (show i.val.succ ≤ K from i.isLt)).trans fit
    let f : Fin L → Fin p := fun j ↦ ⟨i.val * L + j.val, by omega⟩
    have hf : Function.Injective f := by
      intro j k h
      have e : i.val * L + j.val = i.val * L + k.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel e)
    have eq : blocks p K L i = Set.range f := by
      ext x
      constructor
      · rintro ⟨lo, hi⟩
        refine ⟨⟨x.val - i.val * L, by omega⟩, Fin.ext ?_⟩
        exact Nat.add_sub_of_le lo
      · rintro ⟨j, rfl⟩
        change i.val * L ≤ i.val * L + j.val ∧ i.val * L + j.val < i.val * L + L
        omega
    rw [eq, Set.ncard_range_of_injective hf]
    simp

theorem layout {p K L : ℕ} (fit : K * L ≤ p) :
    ∃ B : Fin K → Set (Fin p), DisjointBlocks B ∧ ∀ i, (B i).ncard = L :=
  ⟨blocks p K L, layout_spec fit⟩

end Front
