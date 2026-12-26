import Shared.Complexity.Definitions.CircuitClasses

namespace Delay

def pack (x : List Bool) (n : ℕ) : List Bool :=
  x ++ [true] ++ List.replicate (n - x.length - 1) false

theorem length_pack {x : List Bool} {n : ℕ} (h : x.length < n) : (pack x n).length = n := by
  simp [pack] <;> omega

private theorem drop_zeros (k : ℕ) (xs : List Bool) :
    (List.replicate k false ++ true :: xs).dropWhile Bool.not = true :: xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem pack_injective (n : ℕ) : Function.Injective (fun x ↦ pack x n) := by
  intro x y h
  change pack x n = pack y n at h
  have hr := congrArg (fun z : List Bool ↦ z.reverse.dropWhile Bool.not) h
  simpa only [pack, List.reverse_append, List.reverse_replicate, List.reverse_singleton,
    List.cons_append, List.nil_append, drop_zeros, List.cons.injEq, true_and, List.reverse_inj,
    eq_self] using hr

def padded (H : Complexity.Lang) (G : ℕ → ℕ → Prop) : Complexity.Lang :=
  {z | ∃ x : List Bool, x.length < z.length ∧ z = pack x z.length ∧ G z.length x.length ∧ x ∈ H}

theorem pack_mem_padded {H : Complexity.Lang} {G : ℕ → ℕ → Prop} {x : List Bool} {n : ℕ}
    (le : x.length < n) (g : G n x.length) : pack x n ∈ padded H G ↔ x ∈ H := by
  change (∃ y : List Bool, y.length < (pack x n).length ∧ pack x n = pack y (pack x n).length ∧
    G (pack x n).length y.length ∧ y ∈ H) ↔ x ∈ H
  rw [length_pack le]
  constructor
  · rintro ⟨y, _, he, _, hy⟩
    rw [pack_injective n he]
    exact hy
  · exact fun hx ↦ ⟨x, le, rfl, g, hx⟩

private theorem ofFn_pack {m n : ℕ} (le : m < n) (x : Fin m → Bool) :
    List.ofFn (fun i : Fin n ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else decide (i.val = m)) =
      pack (List.ofFn x) n := by
  unfold pack
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact (length_pack (x := List.ofFn x) (n := n) (by simpa using le)).symm
  intro i _ _
  have h₀ : (List.ofFn x).length = m := List.length_ofFn
  have h₁ : (List.ofFn x ++ [true]).length = m + 1 := by simp
  rcases lt_trichotomy i m with h | h | h
  · rw [List.getElem_append_left (show i < (List.ofFn x ++ [true]).length by omega),
      List.getElem_append_left (show i < (List.ofFn x).length by omega)]
    simp [h]
  · subst i
    rw [List.getElem_append_left (show m < (List.ofFn x ++ [true]).length by omega),
      List.getElem_append_right (show (List.ofFn x).length ≤ m by omega)]
    simp
  · rw [List.getElem_append_right (show (List.ofFn x ++ [true]).length ≤ i by omega)]
    simp [h.not_gt, h.ne']

theorem pinned {H : Complexity.Lang} {G : ℕ → ℕ → Prop} {m n : ℕ} (le : m < n) (g : G n m) :
    ∃ b : Fin n → Bool, (fun x : Fin m → Bool ↦ Complexity.atLength (padded H G) n
      (fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else b i)) = Complexity.atLength H m := by
  refine ⟨fun i ↦ decide (i.val = m), ?_⟩
  funext x
  simp only [Complexity.atLength, decide_eq_decide, ofFn_pack le]
  apply pack_mem_padded
  · simpa using le
  · simpa using g

end Delay
