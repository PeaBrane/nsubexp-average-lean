import Front.LeafProgram

namespace Front

variable {X J : Type} [DecidableEq X]

/-- Enumerate a subset in the order of the supplied coordinates. -/
def labelSet (coord : X → ℕ) (xs : List X) (s : Finset X) : SubsetLabel :=
  (xs.filter fun x ↦ decide (x ∈ s)).map coord

theorem mem_labelSet (coord : X → ℕ) (xs : List X) (hc : Function.Injective coord)
    (cover : ∀ x, x ∈ xs) (i : X) (s : Finset X) : coord i ∈ labelSet coord xs s ↔ i ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    have eq := hc he
    subst x
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro h
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨cover i, by simp [h]⟩, rfl⟩

theorem labelSet_injective (coord : X → ℕ) (xs : List X) (hc : Function.Injective coord)
    (cover : ∀ x, x ∈ xs) : Function.Injective (labelSet coord xs) := by
  intro s t h
  ext i
  rw [← mem_labelSet coord xs hc cover i s, ← mem_labelSet coord xs hc cover i t, h]

private theorem labelSet_cons (coord : X → ℕ) (x : X) (xs : List X) (s : Finset X) :
    labelSet coord (x :: xs) s =
      if x ∈ s then coord x :: labelSet coord xs s else labelSet coord xs s := by
  by_cases hx : x ∈ s <;> simp [labelSet, hx]

private theorem removeLabel_cons (i j : ℕ) (ys : SubsetLabel) :
    removeLabel i (j :: ys) = if j ≠ i then j :: removeLabel i ys else removeLabel i ys := by
  by_cases h : j = i <;> simp [removeLabel, h]

private theorem remove_labelSet (coord : X → ℕ) (xs : List X) (hc : Function.Injective coord)
    (i : X) (s : Finset X) :
    removeLabel (coord i) (labelSet coord xs s) = labelSet coord xs (s.erase i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [labelSet_cons, labelSet_cons]
    by_cases hx : x ∈ s
    · rw [if_pos hx, removeLabel_cons, ih]
      have hne : coord x ≠ coord i ↔ x ≠ i := not_congr hc.eq_iff
      simp only [Finset.mem_erase, hx, and_true, hne]
    · simp [Finset.mem_erase, hx, ih]

theorem addSubset_label (coord : X → ℕ) (xs : List X) (hc : Function.Injective coord)
    (cover : ∀ x, x ∈ xs) (i : X) (s : Finset X) :
    addSubset (coord i) (labelSet coord xs s) = mapGate (labelSet coord xs) (subsetGate i s) := by
  have hm := mem_labelSet coord xs hc cover i s
  by_cases hi : i ∈ s
  · simp only [addSubset, if_pos (hm.mpr hi), subsetGate, if_pos hi, mapGate,
      remove_labelSet coord xs hc]
  · simp only [addSubset, if_neg (mt hm.mp hi), subsetGate, if_neg hi, mapGate]

variable [Fintype X] (U : J → Finset X) (coord : X → ℕ) (xs : List X) (term : J → ℕ)

def labelTerm (a : LeafIndex U) : TermLabel := (term a.1, labelSet coord xs a.2.val)

theorem labelTerm_injective (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs)
    (hj : Function.Injective term) : Function.Injective (labelTerm U coord xs term) := by
  rintro ⟨j, a⟩ ⟨k, b⟩ h
  have eq : j = k := hj (congrArg Prod.fst h)
  subst k
  have same : a = b := Subtype.ext (labelSet_injective coord xs hc cover (congrArg Prod.snd h))
  rw [same]

theorem subTerm_label (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs)
    (i : X) (a : LeafIndex U) :
    subTerm (coord i) (labelTerm U coord xs term a) =
      mapGate (labelTerm U coord xs term) (visibleGate U i a) := by
  have hm : coord i ∈ (labelTerm U coord xs term a).2 ↔ i ∈ a.2.val :=
    mem_labelSet coord xs hc cover i a.2.val
  by_cases hi : i ∈ a.2.val
  · rw [subTerm, if_pos (hm.mpr hi), visibleGate, if_pos hi]
    simp only [mapGate, labelTerm, visibleDrop, remove_labelSet coord xs hc]
  · simp only [subTerm, if_neg (mt hm.mp hi), visibleGate, if_neg hi, mapGate]

end Front
