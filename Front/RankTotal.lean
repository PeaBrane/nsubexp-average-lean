import Front.RankPair

namespace Front

variable {X R : Type} [DecidableEq X] [CommRing R]

theorem applyPair_keep (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) (b : Fin 6)
    (l : b ≠ 3) (r : b ≠ 4) (t : b ≠ 5) : bank (applyPair xs v p) b = bank v b := by
  rw [applyPair_eq, ← pairProduct_keep xs v p b l r]
  funext s
  simp [bank, rankAccumulate, t, carry, evalIndexed, ringOp]

theorem allPairs_total (xs : List X) (v : RankFile X R) (ps : List (ℕ × ℕ)) (s : Finset X) :
    bank (ps.foldl (applyPair xs) v) 5 s =
      bank v 5 s + (ps.map (rankCharge xs (bank v 0) (bank v 1) s)).sum := by
  induction ps generalizing v with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, applyPair_total,
      applyPair_keep xs v p 0 (by decide) (by decide) (by decide),
      applyPair_keep xs v p 1 (by decide) (by decide) (by decide),
      List.map_cons, List.sum_cons, add_assoc]

theorem allPairs_keep (xs : List X) (v : RankFile X R) (ps : List (ℕ × ℕ)) :
    bank (ps.foldl (applyPair xs) v) 2 = bank v 2 := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih, applyPair_keep xs v p 2 (by decide) (by decide) (by decide)]

def rankSequence (xs : List X) := (rankPairs xs.length).flatMap (pairGates xs)

theorem rankSequence_eval (xs : List X) (v : RankFile X R) :
    (rankSequence xs).foldl (fun y g a => evalIndexed y (g a)) v =
      (rankPairs xs.length).foldl (applyPair xs) v := by
  unfold rankSequence
  generalize rankPairs xs.length = ps
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.foldl_append, ih]
    rfl

theorem rankSequence_value (xs : List X) (v : RankFile X R) (s : Finset X)
    (h : s.card ≤ xs.length) (zero : bank v 5 s = 0) :
    let w := (rankSequence xs).foldl (fun y g a => evalIndexed y (g a)) v
    bank w 5 s - bank w 2 s =
      downRank xs (bank v 0) (bank v 1) s.card s - bank v 2 s := by
  dsimp only
  rw [rankSequence_eval, allPairs_total, allPairs_keep, zero, zero_add, rankCharge_sum _ _ _ _ _ h]

end Front
