import Front.FiberCode

namespace Front.GroupOrder

variable {A B R : Type} [CommRing R] (q : GroupOrder A B)

def readAt (v : A → R) (b : B) (i : ℕ) : R := (((q.group b)[i]?).map v).getD 0

private theorem readAt_add (ok : q.Valid) (v : A → R) (t : ℕ) (b : B) (i : ℕ) :
    q.readAt (fun a ↦ evalIndexed v (q.addAt t a)) b i =
      q.readAt v b i + q.readAt v b (i + 2 ^ t) := by
  by_cases hi : i < (q.group b).length
  · obtain ⟨key, rank⟩ := ok b i hi
    unfold readAt
    rw [List.getElem?_eq_getElem hi]
    change evalIndexed v (q.addAt t (q.group b)[i]) =
      v (q.group b)[i] + (((q.group b)[i + 2 ^ t]?).map v).getD 0
    rw [addAt, key, rank]
    cases (q.group b)[i + 2 ^ t]? <;> simp [evalIndexed, ringOp]
  · have out := Nat.le_of_not_lt hi
    have farther : (q.group b).length ≤ i + 2 ^ t := out.trans (Nat.le_add_right _ _)
    simp [readAt, List.getElem?_eq_none out, List.getElem?_eq_none farther]

/-- After t layers, each position sums the next 2^t entries, counting missing entries as zero. -/
theorem readAt_window (ok : q.Valid) (v : A → R) (t : ℕ) (b : B) (i : ℕ) :
    q.readAt ((List.range t).foldl (fun y j a ↦ evalIndexed y (q.addAt j a)) v) b i =
      ∑ k ∈ Finset.range (2 ^ t), q.readAt v b (i + k) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [readAt_add q ok, ih i, ih (i + 2 ^ t), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_assoc]

end Front.GroupOrder
