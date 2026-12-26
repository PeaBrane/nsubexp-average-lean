import Shared.Algebra.Polynomial.Roots

/-! Soundness of a suffix check with one fresh field element per round. -/

namespace Jet

open Finset Polynomial
open scoped Classical

/-- At a step from j+1 remaining rounds to j, the check and the next state
depend on the current state and a single fresh letter. -/
structure SuffixTest (K X : Type*) where
  step : ℕ → X → K → X
  passes : ℕ → X → K → Prop
  bad : ℕ → X → Prop
  terminal : X → Prop

namespace SuffixTest
variable {K X : Type*} (V : SuffixTest K X)

def accepts : (m : ℕ) → X → (Fin m → K) → Prop
  | 0, x, _ => V.terminal x
  | j + 1, x, u => V.passes j x (u 0) ∧ accepts j (V.step j x (u 0)) (Fin.tail u)

variable [Fintype K]

noncomputable def count (m : ℕ) (x : X) : ℕ :=
  #{u : Fin m → K | V.accepts m x u}

noncomputable def escapes (j : ℕ) (x : X) : Finset K :=
  {a | V.passes j x a ∧ ¬ V.bad j (V.step j x a)}

theorem mem_escapes {j : ℕ} {x : X} {a : K} :
    a ∈ V.escapes j x ↔ V.passes j x a ∧ ¬ V.bad j (V.step j x a) := by
  simp only [escapes, mem_filter, mem_univ, true_and]

theorem count_succ (j : ℕ) (x : X) :
    V.count (j + 1) x = ∑ a : K, if V.passes j x a then V.count j (V.step j x a) else 0 := by
  unfold count
  rw [card_filter, ← (Fin.consEquiv fun _ : Fin (j + 1) => K).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : V.passes j x a
  · rw [if_pos ha, card_filter]
    simp only [Fin.consEquiv_apply, accepts, Fin.cons_zero, Fin.tail_cons, ha, true_and]
  · simp only [Fin.consEquiv_apply, accepts, Fin.cons_zero, ha, false_and, if_false,
      sum_const_zero]

private theorem count_le (j : ℕ) (x : X) : V.count j x ≤ Fintype.card K ^ j := by
  unfold count
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    (card_le_card (filter_subset (fun u => V.accepts j x u) univ))

/-- From a bad state, every accepted word must escape at some round.
This bound also covers the empty suffix, where the terminal test rejects. -/
theorem soundness {m s : ℕ} (terminal_bad : ∀ x, V.bad 0 x → ¬ V.terminal x)
    (few : ∀ j < m, ∀ x, V.bad (j + 1) x → #(V.escapes j x) ≤ s)
    {x : X} (hx : V.bad m x) :
    V.count m x ≤ m * s * Fintype.card K ^ (m - 1) := by
  induction m generalizing x with
  | zero => simp [count, accepts, terminal_bad x hx]
  | succ j ih =>
    let q := Fintype.card K
    let B := j * s * q ^ (j - 1)
    have tail : ∀ y, V.bad j y → V.count j y ≤ B :=
      fun y hy => ih (x := y) (fun i hi => few i (Nat.lt_succ_of_lt hi)) hy
    calc
      V.count (j + 1) x ≤ ∑ a : K, ((if a ∈ V.escapes j x then q ^ j else 0) + B) := by
        rw [count_succ]
        refine sum_le_sum fun a _ => ?_
        by_cases ha : V.passes j x a
        · rw [if_pos ha]
          by_cases hy : V.bad j (V.step j x a)
          · exact (tail _ hy).trans (Nat.le_add_left _ _)
          have he : a ∈ V.escapes j x := V.mem_escapes.mpr ⟨ha, hy⟩
          rw [if_pos he]
          exact (V.count_le j _).trans (Nat.le_add_right _ _)
        rw [if_neg ha]
        exact Nat.zero_le _
      _ = #(V.escapes j x) * q ^ j + q * B := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
          sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_univ]
      _ ≤ s * q ^ j + q * B :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (few j (Nat.lt_succ_self j) x hx)) _
      _ = (j + 1) * s * Fintype.card K ^ (j + 1 - 1) := by
        change s * q ^ j + q * (j * s * q ^ (j - 1)) = (j + 1) * s * q ^ j
        have he : q * (j * s * q ^ (j - 1)) = j * s * q ^ j := by
          cases j with
          | zero => simp
          | succ i =>
            change q * ((i + 1) * s * q ^ i) = (i + 1) * s * q ^ (i + 1)
            rw [pow_succ]
            ring
        rw [he]
        ring

section Lines
variable [Field K]

/-- At each step, compare the claimed value against the proposed line's
endpoints, then compare the line at the fresh point against the next claim. -/
def ofLines (step : ℕ → X → K → X) (op : ℕ → X → K → K → K)
    (claim truth : ℕ → X → K) (R : ℕ → X → K[X]) : SuffixTest K X where
  step := step
  passes j x a := claim (j + 1) x = op j x ((R j x).eval 0) ((R j x).eval 1) ∧
    (R j x).eval a = claim j (step j x a)
  bad j x := claim j x ≠ truth j x
  terminal x := claim 0 x = truth 0 x

theorem polynomial_collision {s : ℕ} (p r : K[X]) (hp : p.natDegree ≤ s)
    (hr : r.natDegree ≤ s) (op : K → K → K)
    (hdiff : op (r.eval 0) (r.eval 1) ≠ op (p.eval 0) (p.eval 1)) :
    #{a : K | r.eval a = p.eval a} ≤ s :=
  Polynomial.card_filter_eval_eq_eval_le (fun h => hdiff (by rw [h])) hr hp univ

/-- The polynomial hypotheses concern individual lines at a fixed state.
The proposed line cannot depend on the fresh field element. -/
theorem polynomial_soundness {m s : ℕ}
    (step : ℕ → X → K → X) (op : ℕ → X → K → K → K)
    (claim truth : ℕ → X → K) (R P : ℕ → X → K[X])
    (hr : ∀ j < m, ∀ x, (R j x).natDegree ≤ s)
    (hp : ∀ j < m, ∀ x, (P j x).natDegree ≤ s)
    (hline : ∀ j < m, ∀ x a, (P j x).eval a = truth j (step j x a))
    (hrec : ∀ j < m, ∀ x, truth (j + 1) x = op j x ((P j x).eval 0) ((P j x).eval 1))
    {x : X} (hx : claim m x ≠ truth m x) :
    (ofLines step op claim truth R).count m x ≤ m * s * Fintype.card K ^ (m - 1) := by
  refine (ofLines step op claim truth R).soundness (m := m) (s := s) (x := x)
    (fun _ h => h) ?_ hx
  intro j hj y hy
  let E := (ofLines step op claim truth R).escapes j y
  change #E ≤ s
  rcases E.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
  · simp [hempty]
  have hpass : claim (j + 1) y = op j y ((R j y).eval 0) ((R j y).eval 1) :=
    ((ofLines step op claim truth R).mem_escapes.mp ha).1.1
  refine (card_le_card ?_).trans
    (polynomial_collision (P j y) (R j y) (hp j hj y) (hr j hj y) (op j y) ?_)
  · intro b hb
    have hesc := (ofLines step op claim truth R).mem_escapes.mp hb
    have hchk : (R j y).eval b = claim j (step j y b) := hesc.1.2
    have heq : ¬ (claim j (step j y b) ≠ truth j (step j y b)) := hesc.2
    exact mem_filter.mpr ⟨mem_univ _, hchk.trans ((not_not.mp heq).trans (hline j hj y b).symm)⟩
  · rw [← hpass, ← hrec j hj y]
    exact hy

end Lines
end SuffixTest
end Jet
