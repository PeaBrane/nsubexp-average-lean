import Front.VisitLimit
import Front.ValidSplit

namespace Front.Traversal
open Finset

variable {A : Type} {t : Traversal A} {v : A ↪ List Bool} {P : NodeProperty A}
    {D p height limit : ℕ}

private theorem shape {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    {a n s d : ℕ} (budget : visitLimit p (2^D) ≤ limit) (hp : height ≤ p) (hd : D ≤ p)
    (c : X ≃ Fin n) (e : J ≃ Fin (2 ^ a)) (U : J → Finset X)
    (hu : ∀ j, s ≤ (U j).card) (room : 2^14 * (2^d)^11 * a ≤ s)
    (width : 2 ^ d * n ≤ D) (depth : d ≤ height) :
    a ≤ s ∧ a ≤ n ∧ ∀ b k, k ≤ d → (encVisit ((b,k),nodeInput e c U)).length ≤ limit := by
  have an : a ≤ s :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2^14 * (2^d)^11 by positivity)).trans room
  have fit := an.trans (node_size c e U hu)
  have nd := (Nat.le_mul_of_pos_left n (Nat.two_pow_pos d)).trans width
  have cmd (b : Bool) (k : ℕ) (hk : k ≤ d) :
      (encVisit ((b,k),nodeInput e c U)).length ≤ limit :=
    (visitLimit_bound e c U b (hk.trans (depth.trans hp)) fit (nd.trans hd)
      (Nat.pow_le_pow_right (by decide) (fit.trans nd))).trans budget
  exact ⟨an,fit,cmd⟩

/-- Size checks are inactive throughout a legal run. Simultaneously
establish the semantic assertion for every result passed to the parent. -/
theorem eval_sound (rules : t.Rules P D) (bound : OutputBound P v D height limit)
    (budget : visitLimit p (2^D) ≤ limit) (hp : height ≤ p) (hd : D ≤ p)
    (d : ℕ) {I X J : Type} [Fintype I] [Fintype X] [DecidableEq X] [Fintype J]
    {a n s : ℕ} (i : I ≃ Fin (2 ^ d)) (c : X ≃ Fin n) (e : J ≃ Fin (2 ^ a))
    (U : J → Finset X) (ha : 1 ≤ a) (hu : ∀ j, s ≤ (U j).card)
    (room : 2^14 * (2^d)^11 * a ≤ s) (width : 2 ^ d * n ≤ D) (depth : d ≤ height) :
    P i c e U (t.eval (List.range (2 ^ D)) d (nodeInput e c U)) ∧
      t.Within v (List.range (2 ^ D)) limit d (nodeInput e c U) := by
  induction d generalizing I X J a n s with
  | zero =>
    obtain ⟨an,fit,cmd⟩ := shape budget hp hd c e U hu room width depth
    have ok := rules.base i c e U (by simpa using width) (fun j => an.trans (hu j))
    rw [Within]
    exact ⟨ok,cmd false 0 le_rfl,bound i c e U _ depth width fit ok⟩
  | succ d ih =>
    obtain ⟨_,fit,cmd⟩ := shape budget hp hd c e U hu room width depth
    obtain ⟨l,r,q,dim,pair,left,right,gen,eqL,eqR,eqQ,side,joint,small,next⟩ :=
      valid_split i c e U ha hu room width
    have sm := (Nat.mul_le_mul_left (2^14 * (2^d)^11)
      (show a + prefixWidth a ≤ a + 2 * prefixWidth a by omega)).trans next
    have recSide (b : Bool) := ih (Equiv.refl _) (childIndex l) (sideOrder e q)
      (r.sideSets U b) (by omega) (side b) sm small (by omega)
    have recJoint := ih (Equiv.refl _) (childIndex l) (jointOrder e q)
      (r.jointSets U) (by omega) joint next small (by omega)
    have ok := rules.fork i c e U r q _ _ _ _ width dim pair left right gen
      (recSide false).1 (recSide true).1 recJoint.1
    have same : P i c e U (t.eval (List.range (2 ^ D)) (d+1) (nodeInput e c U)) := by
      rw [eval]
      dsimp only
      rw [eqL,eqR,eqQ]
      exact ok
    refine ⟨same, ?_⟩
    rw [Within]
    dsimp only
    rw [eqL,eqR,eqQ]
    exact ⟨cmd false _ le_rfl,cmd true _ (Nat.le_succ _),bound i c e U _ depth width fit same,
      (recSide false).2,(recSide true).2,recJoint.2⟩

end Front.Traversal
