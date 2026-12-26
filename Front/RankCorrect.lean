import Front.RankCircuit

namespace Front

variable {X R : Type} [DecidableEq X] [CommRing R] {m : ℕ} (f : Finset X ≃ Fin m)
    (xs : List X) (z : ℕ → R)

def rankRead (b : Fin 6) (s : Finset X) := z (bankOrder f (b,s)).val

private def afterReset (a : RankSlot (Finset X)) :=
  gateStep z (indexLayer (bankOrder f) (bankOrder f) resetRank).2 (bankOrder f a).val

private theorem reset_zero (s : Finset X) : bank (afterReset f z) 5 s = 0 := by
  rw [bank, afterReset, indexLayer_eval]
  simp [resetRank, clearGate, evalIndexed, ringOp]

private theorem reset_keep (b : Fin 6) (hb : b ≠ 5) :
    bank (afterReset f z) b = rankRead f z b := by
  funext s
  rw [bank, afterReset, indexLayer_eval]
  simp [resetRank, hb, carry, evalIndexed, ringOp, rankRead]

theorem rankRows_eval (s : Finset X) (bound : s.card ≤ xs.length) :
    evalRow (rankRows f xs) z (f s).val =
      downRank xs (rankRead f z 0) (rankRead f z 1) s.card s - rankRead f z 2 s := by
  let e := bankOrder f
  let y := gateStep z (indexLayer e e resetRank).2
  let gs := rankSequence xs
  rw [rankRows, evalRow_append, evalRow_append]
  change gateStep (evalRow (indexCode e id gs) y) (indexLayer e f finishRank).2 (f s).val = _
  rw [indexLayer_eval, indexCode_eval]
  have h := rankSequence_value xs (afterReset f z) s bound (reset_zero f z s)
  dsimp only at h
  rw [reset_keep f z 0 (by decide), reset_keep f z 1 (by decide), reset_keep f z 2 (by decide)] at h
  exact h

end Front
