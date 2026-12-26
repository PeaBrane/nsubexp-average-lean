import Front.MaskProgram

namespace Front

theorem testSelector_eq {X : Type} [DecidableEq X] {n : ℕ}
    (coord : X → ℕ) (xs : List X) (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs)
    (W : Fin n → Finset X) (labels : Fin n → SubsetLabel)
    (hl : ∀ i x, coord x ∈ labels i ↔ x ∈ W i)
    (hsep : ∀ i j, i ≠ j → ∃ x, x ∈ W j ∧ x ∉ W i)
    (s : Finset X) :
    testSelector (List.ofFn labels) (labelSet coord xs s) = true ↔ SelectorAdmissible W s := by
  have inj : Function.Injective labels := by
    intro i j h
    by_contra ne
    obtain ⟨x, hx, hn⟩ := hsep i j ne
    apply hn
    rw [← hl i x, h, hl j x]
    exact hx
  have test (i j : Fin n) :
      hitMask (labels i) (labels j) (labelSet coord xs s) = true ↔
        i = j ∨ ∃ k ∈ labelSet coord xs s, k ∈ labels j ∧ k ∉ labels i := by
    simp [hitMask, List.any_eq_true, inj.eq_iff]
  rw [testSelector, pairs, List.all_eq_true]
  constructor
  · intro ok i j ne
    have member (a : Fin n) : labels a ∈ List.ofFn labels := List.mem_ofFn.mpr ⟨a, rfl⟩
    have hit : hitMask (labels i) (labels j) (labelSet coord xs s) = true :=
      ok (labels i, labels j) (List.mem_flatMap.mpr
        ⟨labels i, member i, List.mem_map.mpr ⟨labels j, member j, rfl⟩⟩)
    obtain ⟨k, hk, hy, hn⟩ := ((test i j).mp hit).resolve_left ne
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    exact ⟨x, (mem_labelSet coord xs hc cover x s).mp hk, (hl j x).mp hy,
      fun hx ↦ hn ((hl i x).mpr hx)⟩
  · intro ok p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    apply (test i j).mpr
    by_cases h : i = j
    · exact Or.inl h
    obtain ⟨x, hx, hy, hn⟩ := ok i j h
    exact Or.inr ⟨coord x, (mem_labelSet coord xs hc cover x s).mpr hx,
      (hl j x).mpr hy, fun hi ↦ hn ((hl i x).mp hi)⟩

end Front
