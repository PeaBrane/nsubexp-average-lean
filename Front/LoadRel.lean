import Front.Network

namespace Front.Schedule

variable {d : ℕ} {I X J A R : Type} {U : J → Finset X}
  [Zero A] [Mul A] [Zero R] [Mul R]

/-- A side branch uses at most one parent factor. A correction branch
can multiply two. In both cases the mask can instead force zero. -/
theorem load_rel (tree : Schedule d I X J U) [fx : Fintype X] [dx : DecidableEq X]
    [fj : Fintype J] (P : ℕ → A → R → Prop) (zero : ∀ n, P n 0 0)
    (keep : ∀ {n a r}, P n a r → P (n * 2) a r)
    (mul : ∀ {n a b r s}, P n a r → P n b s → P (n * 2) (a*b) (r*s))
    (n : ℕ) (f : Factors I X J A) (g : Factors I X J R)
    (h : ∀ j i z, P n (f j i z) (g j i z)) :
    ∀ k, P (n * 2^d) (tree.network.load f k) (tree.network.load g k) := by
  revert fx dx fj n f g h
  induction tree with
  | leaf i unique xs once cover a terms room =>
    intro _ _ _ n f g h
    rw [network, pow_zero, mul_one]
    exact fun k => h k.1 i (writeSet _ k.2.val)
  | @fork I X J U d a l r left right diag hl hr hd =>
    intro _ _ _ n f g h
    rw [network, pow_succ' (2 : ℕ), ← mul_assoc]
    rintro ⟨b, ((⟨M,t⟩ | ⟨M,t⟩) | ⟨C,t⟩)⟩
    · refine hl (n*2) (r.side f false b M) (r.side g false b M) ?_ t
      intro j i z
      unfold Routing.side sideFactors
      split
      · exact keep (h _ _ _)
      · exact zero _
    · refine hr (n*2) (r.side f true b M) (r.side g true b M) ?_ t
      intro j i z
      unfold Routing.side sideFactors
      split
      · exact keep (h _ _ _)
      · exact zero _
    · refine hd (n*2) (r.joint f b C) (r.joint g b C) ?_ t
      intro j i z
      unfold Routing.joint jointFactors
      split
      · exact mul (h _ _ _) (h _ _ _)
      · exact zero _

end Front.Schedule
