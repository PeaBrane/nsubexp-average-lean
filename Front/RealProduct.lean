import Front.ReplyOffsets

namespace Front

/-- Active products start with a singleton request and can only gain requests. -/
theorem pattern_nonempty {p : ℕ} (tree : CoreSchedule p) (k : tree.network.Key) :
    patternTable tree k ≠ ReadProduct.reads [] := by
  refine tree.load_rel (fun _ (a : ReadProduct (SlotPattern p)) (_ : ℕ) ↦ a ≠ .reads [])
    (fun _ h ↦ by cases h) (fun h ↦ h) ?_ 1
    (fun j i z ↦ ReadProduct.reads [(j, i, z)]) (fun _ _ _ ↦ 0)
    (fun _ _ _ h ↦ by cases h) k
  intro n a b r s ha _
  cases a with
  | masked => cases b <;> intro h <;> cases h
  | reads xs =>
    cases xs with
    | nil => exact (ha rfl).elim
    | cons x xs => cases b <;> intro h <;> cases h

private theorem prefix_prod {n K : ℕ} {R : Type} [CommRing R] (len : n ≤ K) (f : Fin K → R) :
    (List.ofFn fun i : Fin n ↦ f (Fin.castLE len i)).prod =
      ∏ i : Fin K, if i.val < n then f i else 1 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    cases K with
    | zero => omega
    | succ K =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      change f 0 * _ = (if 0 < n.succ then f 0 else 1) *
        ∏ i : Fin K, if i.val.succ < n.succ then f i.succ else 1
      simp only [Nat.zero_lt_succ, if_true, Nat.succ_lt_succ_iff]
      exact congrArg (f 0 * ·) (ih (Nat.le_of_succ_le_succ len) (fun i ↦ f i.succ))

/-- Padding contributes ones, except that a masked product has a zero in its first slot. -/
theorem finish_padded {K : ℕ} {R : Type} [CommRing R] (a : ReadProduct FactorSlot)
    (hk : 0 < K) (ne : a ≠ .reads []) (len : a.slots.length ≤ K) (f : Fin K → R) :
    a.finish f = ∏ i : Fin K, (if i.val < a.slots.length then f i else
      if i.val = 0 then 0 else 1) := by
  cases a with
  | masked =>
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin K)) ?_
    simp [ReadProduct.slots]
  | reads xs =>
    change xs.length ≤ K at len
    have pos : 0 < xs.length := by
      cases xs with
      | nil => exact (ne rfl).elim
      | cons => exact Nat.succ_pos _
    rw [ReadProduct.finish, ReadProduct.slots]
    calc
      _ = (List.ofFn fun i : Fin xs.length ↦ f (Fin.castLE len i)).prod := by
        refine congrArg List.prod (congrArg List.ofFn ?_)
        funext i
        exact dif_pos (i.isLt.trans_le len)
      _ = ∏ i : Fin K, (if i.val < xs.length then f i else 1) := prefix_prod len f
      _ = _ := by
        refine Finset.prod_congr rfl ?_
        intro i _
        by_cases hi : i.val < xs.length
        · simp [hi]
        · have hn : i.val ≠ 0 := by omega
          simp [hi, hn]

end Front
