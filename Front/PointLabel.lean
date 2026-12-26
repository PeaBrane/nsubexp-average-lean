import Front.PointProgram

namespace Front
open SumsOfProducts

variable {I X : Type} {m n : ℕ} (i : I ≃ Fin m) (c : X ≃ Fin n)

private theorem position_iff (p : ℕ × ℕ) :
    p ∈ pointPositions m n ↔ ∃ u w, p = ((i u).val, (c w).val) := by
  rw [pointPositions, pairs, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    refine ⟨i.symm ⟨a, List.mem_range.mp ha⟩, c.symm ⟨b, List.mem_range.mp hb⟩, ?_⟩
    simp
  · rintro ⟨u, w, rfl⟩
    exact ⟨(i u).val, List.mem_range.mpr (i u).isLt,
      List.mem_map.mpr ⟨(c w).val, List.mem_range.mpr (c w).isLt, rfl⟩⟩

private theorem pointTest_at (x : Points I X) (u : I) (w : X) :
    pointTest i c x ((i u).val, (c w).val) = decide (x u w = 1) := by
  simp [pointTest, (i u).isLt, (c w).isLt]

theorem pointLabel_mem (x : Points I X) (u : I) (w : X) :
    (i u).val * n + (c w).val ∈ pointLabel i c x ↔ x u w = 1 := by
  rw [pointLabel, List.mem_map]
  constructor
  · rintro ⟨p, hp, flat⟩
    obtain ⟨pos, bit⟩ := List.mem_filter.mp hp
    obtain ⟨v, y, rfl⟩ := (position_iff i c p).mp pos
    have same : (v, y) = (u, w) := by
      apply (blockOrder i c).injective
      apply Fin.ext
      rw [blockOrder_index, blockOrder_index]
      exact flat
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [pointTest_at, decide_eq_true_eq] at bit
    exact bit
  · intro bit
    refine ⟨((i u).val, (c w).val), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (position_iff i c _).mpr ⟨u, w, rfl⟩
    · rw [pointTest_at, decide_eq_true_eq]
      exact bit

theorem pointLabel_injective : Function.Injective (pointLabel i c) := by
  intro x y h
  funext u w
  have same : x u w = 1 ↔ y u w = 1 := by
    rw [← pointLabel_mem i c x u w, h, pointLabel_mem]
  rcases bit_cases (x u w) with hx | hx <;> rcases bit_cases (y u w) with hy | hy <;>
    simp [hx, hy] at same ⊢

theorem pointLabel_eq (x : Points I X) (z : DecodeInput)
    (test : ∀ u w, decodedBit z ((i u).val, (c w).val) = decide (x u w = 1)) :
    decodedLabel m n z = pointLabel i c x := by
  have agree (ps : List (ℕ × ℕ)) (sub : ∀ p ∈ ps, p ∈ pointPositions m n) :
      ps.filter (decodedBit z) = ps.filter (pointTest i c x) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have rest := ih (fun q hq ↦ sub q (List.mem_cons_of_mem _ hq))
      obtain ⟨u, w, rfl⟩ := (position_iff i c p).mp (sub p List.mem_cons_self)
      rw [List.filter_cons, List.filter_cons, test, pointTest_at, rest]
  exact congrArg (List.map (flatPosition n)) (agree (pointPositions m n) (fun _ h ↦ h))

end Front
