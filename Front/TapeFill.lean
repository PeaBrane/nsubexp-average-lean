import Front.Data

namespace Front

/-- Preserve the given prefix and assign every designated suffix position its bit. -/
theorem fill_tape {I : Type} (pos : I → ℕ) (inj : Function.Injective pos) (bits : I → Bool)
    (head : List Bool) (n : ℕ) (hlen : head.length ≤ n) (fits : ∀ i, head.length + pos i < n) :
    ∃ w : List Bool, w.length = n ∧ w.take head.length = head ∧
      ∀ i, w.getD (head.length + pos i) false = bits i := by
  let tail := List.ofFn fun i : Fin (n - head.length) ↦
    Function.extend pos bits (fun _ ↦ false) i.val
  have len : tail.length = n - head.length := List.length_ofFn
  refine ⟨head ++ tail, ?_, List.take_left, ?_⟩
  · rw [List.length_append, len, Nat.add_sub_of_le hlen]
  · intro i
    have hi : pos i < tail.length := by
      have := fits i
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
    simp only [tail, List.getElem_ofFn]
    exact inj.extend_apply bits (fun _ ↦ false) i

theorem prefix_getD (w : List Bool) (n : ℕ) (h : n ≤ w.length) :
    (List.range n).map (fun i ↦ w.getD i false) = w.take n := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_take_of_le h]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range, List.getElem_take]
    exact (List.getElem_eq_getD (h := hi.trans_le (List.length_take_le' _ _)) false).symm

end Front
