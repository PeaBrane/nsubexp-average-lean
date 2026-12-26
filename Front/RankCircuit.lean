import Front.RankTotal

namespace Front

def resetRank {A : Type} (p : RankSlot A) : IndexedGate (RankSlot A) :=
  if p.1 = 5 then clearGate p else carry p

def finishRank {A : Type} (s : A) : IndexedGate (RankSlot A) :=
  ((true,false), (5,s), (2,s))

def bankOrder {A : Type} {m : ℕ} (f : A ≃ Fin m) : RankSlot A ≃ Fin (6*m) :=
  (Equiv.prodCongr (Equiv.refl _) f).trans finProdFinEquiv

def rankDepth (l : ℕ) := (l+1)^2 * (2*l+3) + 2

variable {X : Type} [DecidableEq X] {m : ℕ} (f : Finset X ≃ Fin m) (xs : List X)

def rankRows : RowCode :=
  let e := bankOrder f
  ([indexLayer e e resetRank] ++ indexCode e id (rankSequence xs)) ++ [indexLayer e f finishRank]

end Front
