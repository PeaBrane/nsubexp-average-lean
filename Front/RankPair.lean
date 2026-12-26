import Front.RankSweep

namespace Front

variable {X R : Type} [DecidableEq X] [CommRing R]

def applyPair (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) : RankFile X R :=
  (pairGates xs p).foldl (fun y g a => evalIndexed y (g a)) v

omit [DecidableEq X] in
private theorem rankInit_left (p : ℕ × ℕ) (v : RankFile X R) :
    bank (fun a => evalIndexed v (rankInit Finset.card p.1 p.2 a)) 3 =
      fun s => if s.card = p.2 then bank v 0 s else 0 := by
  funext s
  by_cases h : s.card = p.2 <;>
    simp [bank, rankInit, h, evalIndexed, carry, clearGate, ringOp]

omit [DecidableEq X] in
private theorem rankInit_right (p : ℕ × ℕ) (v : RankFile X R) :
    bank (fun a => evalIndexed v (rankInit Finset.card p.1 p.2 a)) 4 =
      fun s => if s.card = p.1 - p.2 then bank v 1 s else 0 := by
  funext s
  by_cases h : s.card = p.1 - p.2 <;>
    simp [bank, rankInit, h, evalIndexed, carry, clearGate, ringOp]

omit [DecidableEq X] in
private theorem bank_multiply (v : RankFile X R) :
    bank (fun a => evalIndexed v (rankMultiply a)) 3 = fun s => bank v 3 s * bank v 4 s := by
  funext s
  simp [bank, rankMultiply, evalIndexed, ringOp]

def pairProduct (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) : RankFile X R :=
  let w := sweepFile false xs (fun a => evalIndexed v (rankInit Finset.card p.1 p.2 a))
  sweepFile true xs (fun a => evalIndexed w (rankMultiply a))

theorem pairProduct_value (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) :
    bank (pairProduct xs v p) 3 = rankPart xs (bank v 0) (bank v 1) p.1 p.2 := by
  rw [pairProduct, sweepFile_left, bank_multiply, sweepFile_left, sweepFile_right,
    rankInit_left, rankInit_right]
  rfl

theorem pairProduct_keep (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) (b : Fin 6)
    (l : b ≠ 3) (r : b ≠ 4) : bank (pairProduct xs v p) b = bank v b := by
  have copy (w : RankFile X R) : bank (fun a => evalIndexed w (rankMultiply a)) b = bank w b := by
    funext s
    simp [bank, rankMultiply, l, carry, evalIndexed, ringOp]
  rw [pairProduct, sweepFile_keep _ _ _ b l r, copy, sweepFile_keep _ _ _ b l r]
  funext s
  simp [bank, rankInit, l, r, carry, evalIndexed, ringOp]

theorem applyPair_eq (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) :
    applyPair xs v p =
      fun a => evalIndexed (pairProduct xs v p) (rankAccumulate Finset.card p.1 a) := by
  simp only [applyPair, pairGates, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem applyPair_total (xs : List X) (v : RankFile X R) (p : ℕ × ℕ) (s : Finset X) :
    bank (applyPair xs v p) 5 s =
      bank v 5 s + rankCharge xs (bank v 0) (bank v 1) s p := by
  rw [applyPair_eq, rankCharge, ← pairProduct_value]
  have total := pairProduct_keep xs v p 5 (by decide) (by decide)
  rw [← total]
  by_cases h : s.card = p.1 <;>
    simp [bank, evalIndexed, rankAccumulate, ringOp, carry, h]

end Front
