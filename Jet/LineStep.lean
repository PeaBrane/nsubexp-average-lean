import Jet.Chain
import CslibFrontier.Tactic.NatDegree

/-! The one-stage degree bound needs only the two lines with the bound coordinate fixed. -/

namespace Jet.Chain

open Polynomial Cslib.Logic.PL.ArithQBF

variable {V K : Type} [Field K] [DecidableEq V]

private theorem line_update (x y : Point V K) (v : V) (b a : K) :
    line (Function.update x v b) (Function.update y v 0) a = Function.update (line x y a) v b := by
  funext i
  by_cases hi : i = v
  · subst i
    simp [line]
  · simp only [line, Function.update_of_ne hi]

theorem step_line (o : Op) (v : V) (f : Fn V K) (x y : Point V K) (d : ℕ)
    (child : ∀ b : K, ∃ p : K[X], p.natDegree ≤ d ∧
      ∀ a, p.eval a = f (line (Function.update x v b) (Function.update y v 0) a)) :
    ∃ p : K[X], p.natDegree ≤ (if o = .lin then d + 1 else 2 * d) ∧
      ∀ a, p.eval a = applyStage (o, v) f (line x y a) := by
  obtain ⟨p, hp, ep⟩ := child 0
  obtain ⟨q, hq, eq⟩ := child 1
  refine ⟨o.apply (C (x v) + C (y v) * X) p q, ?_, ?_⟩
  · cases o <;> simp only [Operator.apply, reduceCtorEq, eq_self, ↓reduceIte] <;> nat_degree
  · intro a
    rw [← coe_evalRingHom, Operator.map_apply]
    simp only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, ep, eq, line_update] <;> rfl

end Jet.Chain
