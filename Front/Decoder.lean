import Front.Source

namespace Front.Source

open Cslib.Circuits Cslib.Circuits.Boolean

variable (S : Source)

/-- The extra input bits beyond the clause address are unused. -/
noncomputable def checker (x : List Bool) (W : Circuit Boolean.signature (S.r x) 1) :
    Circuit Boolean.signature (S.width x) 1 :=
  (SuccinctVerifier.badClause (S.D x) W).mapInputs (Fin.castLE (S.qbound x))

theorem checker_size (x : List Bool) (W : Circuit Boolean.signature (S.r x) 1) :
    (S.checker x W).size = (S.D x).size + 3 * W.size + 17 :=
  SuccinctVerifier.size_badClause (S.D x) W

/-- The checker vanishes on all padded addresses iff the witness satisfies every clause. -/
theorem checker_correct (x : List Bool) (W : Circuit Boolean.signature (S.r x) 1) :
    (∀ y o, (S.checker x W).eval Boolean.interpretation y o = false) ↔
      S.accepts x (fun y ↦ W.eval Boolean.interpretation y 0) := by
  rw [accepts, SuccinctVerifier.eval_toCNF_eq_true_iff]
  constructor
  · intro h a
    let y : Fin (S.width x) → Bool := fun i ↦
      if hi : i.val < S.q x then a ⟨i.val, hi⟩ else false
    have hy : y ∘ Fin.castLE (S.qbound x) = a := by
      funext i
      change (if hi : i.val < S.q x then a ⟨i.val, hi⟩ else false) = a i
      rw [dif_pos i.isLt]
    have e := h y 0
    rw [checker, Circuit.eval_mapInputs, hy, SuccinctVerifier.eval_badClause] at e
    simpa using e
  · intro h y o
    have ho : o = 0 := Subsingleton.elim _ _
    rw [checker, Circuit.eval_mapInputs, ho, SuccinctVerifier.eval_badClause, h]
    rfl

end Front.Source
