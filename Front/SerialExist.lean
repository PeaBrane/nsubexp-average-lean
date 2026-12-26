import Front.SerialGate

namespace Front

/-- A duplicate-free list of exactly the labels determines an order on the domain. -/
theorem serial_exists {A B : Type} (u : A → B) (hu : Function.Injective u) (ys : List B)
    (nd : ys.Nodup) (mem : ∀ y, y ∈ ys ↔ ∃ a, u a = y) :
    ∃ e : A ≃ Fin ys.length, serial e u = ys := by
  classical
  have preimage (i : Fin ys.length) : ∃ a, u a = ys[i.val] :=
    (mem _).mp (List.getElem_mem i.isLt)
  choose g hg using preimage
  have pos (i : Fin ys.length) : ys.idxOf (u (g i)) = i.val := by
    rw [hg i]
    exact idxOf_position ys nd i.val i.isLt
  have inj : Function.Injective g := by
    intro i j h
    apply Fin.ext
    rw [← pos i, ← pos j, h]
  have onto : Function.Surjective g := by
    intro a
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ((mem (u a)).mpr ⟨a, rfl⟩)
    exact ⟨⟨i, hi⟩, hu ((hg ⟨i, hi⟩).trans eq)⟩
  refine ⟨(Equiv.ofBijective g ⟨inj, onto⟩).symm, ?_⟩
  exact (congrArg List.ofFn (funext hg)).trans List.ofFn_getElem

theorem leafOutputEquiv {I X : Type} [Subsingleton I] [Fintype X] [DecidableEq X] (i : I) :
    Function.Bijective (readSubset (X := X) i) := by
  constructor
  · intro x y h
    rw [← write_readSubset i x, ← write_readSubset i y, h]
  · intro s
    refine ⟨writeSet I s, ?_⟩
    ext x
    by_cases h : x ∈ s <;> simp [readSubset, writeSet, h]

end Front
