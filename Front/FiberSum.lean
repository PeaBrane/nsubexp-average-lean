import Front.FiberWindow

namespace Front.GroupOrder
variable {A B R : Type} [CommRing R]

private theorem padded_total (xs : List A) (v : A → R) (n : ℕ) (len : xs.length ≤ n) :
    ∑ i ∈ Finset.range n, ((xs[i]?).map v).getD 0 = (xs.map v).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      rw [Finset.sum_range_succ', add_comm]
      simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.map_cons, List.sum_cons] using
        congrArg (v a + ·) (ih n (Nat.le_of_succ_le_succ len))

variable (q : GroupOrder A B) {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m) (d : A)

theorem code_eval (t : ℕ) (ok : q.Valid) (size : q.small t) (z : ℕ → R) (b : B) :
    evalRow (q.code e f d t) z (f b).val =
      ((q.group b).map fun a => z (e a).val).sum := by
  let xs := indexCode e q.addAt (List.range t)
  let y := evalRow xs z
  rw [code, evalRow_append]
  change gateStep y (indexLayer e f (q.first d)).2 (f b).val = _
  rw [indexLayer_eval]
  have read : evalIndexed (fun a => y (e a).val) (q.first d b) =
      q.readAt (fun a => y (e a).val) b 0 := by
    unfold first readAt
    cases (q.group b)[0]? <;> simp [evalIndexed, ringOp]
  rw [read]
  unfold y xs
  rw [indexCode_eval, q.readAt_window ok]
  simp only [Nat.zero_add]
  exact padded_total (q.group b) _ _ (size b)

end Front.GroupOrder
