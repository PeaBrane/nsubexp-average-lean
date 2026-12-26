import Front.SiblingData
import Front.ShuffleActs

namespace Front

variable {P X : Type} {m t k : ℕ} (x y z : P ≃ Fin k) (v : P → SubsetLabel)
    (S : Finset (Finset X)) (f : Finset X ≃ Fin m) (p : ↥S ≃ Fin t)
    (u : Finset X → SubsetLabel)

theorem groupRows_eq (n b d : ℕ) (cs ds zs : RowCode) (data : RankData)
    (tab : subsetTable data.1.1 data.1.2 = serial f u)
    (selectors : data.2 = serial p (fun s => u s.val)) :
    groupRows data (siblings x y z v n b d cs ds zs) =
      localRows x y z v S f p u n b d cs ds zs (packRanks data) := by
  rw [groupRows, tab, selectors, siblingRows_eq x y z v S f p u]
  simp only [siblings, serial_length, localRows]

variable [DecidableEq X] {A B C : Type} {n b d : ℕ} {cs ds zs ranks : RowCode}

def rankOp (xs : List X) : Operation (RankSource S) ↥S :=
  fun w s => downRank xs (fun a => w (.inl (.inl a))) (fun a => w (.inl (.inr a)))
    s.val.card s.val - w (.inr s)

def groupOp (xs : List X) (l : Operation A P) (r : Operation B P) (q : Operation C P) :
    Operation (Branches (Finset X × A) (Finset X × B) (↥S × C)) (P × ↥S) :=
  afterOp (afterOp (branchOp (Finset X) ↥S l r q) (readOp readBranch))
    (blockOp P (rankOp S xs))

theorem localRows_acts (xs : List X) (hu : Function.Injective u) (hv : Function.Injective v)
    {i : A ≃ Fin n} {j : B ≃ Fin b} {a : C ≃ Fin d}
    {l : Operation A P} {r : Operation B P} {q : Operation C P}
    (hl : Acts cs i x l) (hr : Acts ds j y r) (hd : Acts zs a z q)
    (h : Acts ranks (tripleOrder f p) p (rankOp S xs)) :
    Acts (localRows x y z v S f p u n b d cs ds zs ranks) (childOrder f p i j a)
      (blockOrder x p) (groupOp S xs l r q) :=
  ((branch_acts f p hl hr hd).thenRun (shuffleRows_acts S f p x y z u v hu hv)).thenRun
    (h.blocks x)

end Front
