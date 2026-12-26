import Front.Routing
import Front.LeafRead

/-! One node for each path of branch kinds. The recursive children are
shared over all choices of outer group, target mask and input tables. -/
namespace Front

inductive Schedule : ℕ → (I X J : Type) → (J → Finset X) → Type 1 where
  | leaf {I X J : Type} {U : J → Finset X}
      (i : I) (unique : ∀ k, k = i) (l : List X) (once : l.Nodup) (cover : ∀ x, x ∈ l)
      (a : ℕ) (terms : Nat.card J = 2 ^ a) (room : ∀ j, a ≤ (U j).card) :
      Schedule 0 I X J U
  | fork {I X J : Type} {U : J → Finset X} {d a l : ℕ}
      (r : Routing I X J d a l)
      (left : Schedule d (Fin (2^d)) (Suffix l) (J × ↥r.sels) (r.sideSets U false))
      (right : Schedule d (Fin (2^d)) (Suffix l) (J × ↥r.sels) (r.sideSets U true))
      (diag : Schedule d (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels) (r.jointSets U)) :
      Schedule (d+1) I X J U

namespace Schedule

variable {I X J R : Type} {U : J → Finset X} {d : ℕ} [CommRing R]

/-- Denotation of the network of ranked transforms and one-word transforms. -/
def run {d : ℕ} {I X J : Type} {U : J → Finset X}
    (tree : Schedule d I X J U) [Fintype X] [DecidableEq X] [Fintype J]
    (g : Factors I X J R) : Points I X → R :=
  match tree with
  | .leaf i _ l _ _ _ _ _ => leafEval i l U g
  | .fork r left right diag =>
    r.combine (fun b A => left.run (r.side g false b A))
      (fun b B => right.run (r.side g true b B))
      (fun b C => diag.run (r.joint g b C))

theorem run_eq (tree : Schedule d I X J U) [fi : Fintype I] [fx : Fintype X] [dx : DecidableEq X]
    [fj : Fintype J] (g : Factors I X J R) (hidden : ∀ j i, Omits i (U j) (g j i)) :
    tree.run g = factorSum g := by
  revert fi fx dx fj g hidden
  induction tree with
  | leaf i unique l once cover a terms room =>
    intro _ _ _ _ g hidden
    funext z
    rw [run]
    exact leafEval_eq i l _ g z unique once cover hidden
  | @fork I X J U d a l r left right diag ihL ihR ihD =>
    intro _ _ _ _ g hidden
    rw [run, ← r.combine_eq g]
    congr 1
    · funext b A
      exact ihL _ (r.side_omits U g hidden false b A)
    · funext b B
      exact ihR _ (r.side_omits U g hidden true b B)
    · funext b C
      exact ihD _ (r.joint_omits U g hidden b C)

end Schedule
end Front
