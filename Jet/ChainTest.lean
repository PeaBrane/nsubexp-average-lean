import Jet.Chain

/-! A suffix with j + 1 stages left starts at index length − (j + 1).
Each round resamples just the coordinate bound by that stage. -/

namespace Jet.Chain

open Polynomial

variable {V K : Type} [Field K]

def stageAt (ops : List (Stage V)) (j : ℕ) (hj : j < ops.length) : Stage V :=
  ops[ops.length - (j + 1)]'(by omega)

def op (ops : List (Stage V)) (j : ℕ) (x : Point V K) (u v : K) : K :=
  if hj : j < ops.length then
    (stageAt ops j hj).1.apply (x (stageAt ops j hj).2) u v
  else u

variable [DecidableEq V]

def step (ops : List (Stage V)) (j : ℕ) (x : Point V K) (a : K) : Point V K :=
  if hj : j < ops.length then Function.update x (stageAt ops j hj).2 a else x

def truth (f : Fn V K) (ops : List (Stage V)) (j : ℕ) : Fn V K :=
  run f (ops.drop (ops.length - j))

@[simp] theorem truth_zero (f : Fn V K) (ops : List (Stage V)) : truth f ops 0 = f := by
  simp [truth, run]

@[simp] theorem truth_full (f : Fn V K) (ops : List (Stage V)) :
    truth f ops ops.length = run f ops := by
  simp [truth]

theorem truth_succ (f : Fn V K) (ops : List (Stage V)) {j : ℕ} (hj : j < ops.length)
    (x : Point V K) :
    truth f ops (j + 1) x = op ops j x (truth f ops j (step ops j x 0))
      (truth f ops j (step ops j x 1)) := by
  have h := List.drop_eq_getElem_cons (show ops.length - (j + 1) < ops.length by omega)
  rw [show ops.length - (j + 1) + 1 = ops.length - j by omega] at h
  simp only [truth, h, run, applyStage, op, step, dif_pos hj, stageAt]

variable {f : Fn V K} {ops : List (Stage V)} {s m : ℕ}

private theorem degree_drop (bounded : Bounded f s ops) (k : ℕ) :
    Degree (run f (ops.drop k)) s := by
  induction ops generalizing k with
  | nil => simpa only [List.drop_nil, run, Bounded] using bounded
  | cons o os ih =>
    rw [Bounded] at bounded
    cases k with
    | zero => simpa only [List.drop_zero] using bounded.1
    | succ k => simpa only [List.drop_succ_cons] using ih (k := k) bounded.2

/-- The true lines exist by restricting the corresponding suffix to an affine line.
No oracle for line polynomials is part of the test. -/
theorem truth_lines (bounded : Bounded f s ops) :
    ∃ P : ℕ → Point V K → K[X],
      (∀ j, ∀ x, (P j x).natDegree ≤ s) ∧
      (∀ j, ∀ x a, (P j x).eval a = truth f ops j (step ops j x a)) ∧
      (∀ j < ops.length, ∀ x, truth f ops (j + 1) x =
        op ops j x ((P j x).eval 0) ((P j x).eval 1)) := by
  have lines (j : ℕ) (x : Point V K) :
      ∃ p : K[X], p.natDegree ≤ s ∧ ∀ a, p.eval a = truth f ops j (step ops j x a) := by
    by_cases hj : j < ops.length
    · let v := (stageAt ops j hj).2
      have deg : Degree (truth f ops j) s := degree_drop bounded (ops.length - j)
      obtain ⟨p, hp, he⟩ := deg (Function.update x v 0)
        (Function.update (fun _ : V => (0 : K)) v 1)
      refine ⟨p, hp, fun a => (he a).trans (congrArg (truth f ops j) ?_)⟩
      rw [step, dif_pos hj]
      funext i
      by_cases hi : i = v
      · subst i
        simp [line, v]
      · change _ = Function.update x v a i
        simp [line, Function.update_of_ne hi]
    exact ⟨C (truth f ops j x), by simp, fun a => by simp [step, hj]⟩
  choose P hp he using lines
  refine ⟨P, hp, he, fun j hj x => ?_⟩
  rw [he, he]
  exact truth_succ f ops hj x

def test (f : Fn V K) (ops : List (Stage V)) (claim : ℕ → Fn V K)
    (R : ℕ → Point V K → K[X]) : SuffixTest K (Point V K) :=
  SuffixTest.ofLines (step ops) (op ops) claim (truth f ops) R

variable [Fintype K]

/-- False claims need not interpolate anything. The only restriction on proposed
lines is the degree bound, and a line is chosen before the fresh point. -/
theorem suffix_soundness (bounded : Bounded f s ops) (claim : ℕ → Fn V K)
    (R : ℕ → Point V K → K[X]) (suffix : m ≤ ops.length) (len : m ≤ s)
    (fieldSize : 8 * s ^ 2 ≤ Fintype.card K)
    (hr : ∀ j < m, ∀ x, (R j x).natDegree ≤ s)
    {x : Point V K} (falseStart : claim m x ≠ truth f ops m x) :
    8 * (test f ops claim R).count m x ≤ Fintype.card K ^ m := by
  obtain ⟨P, hp, he, recP⟩ := truth_lines bounded
  exact SuffixTest.short_field_error (step ops) (op ops) claim (truth f ops) R P
    len fieldSize hr (fun j _ => hp j) (fun j _ => he j)
    (fun j hj => recP j (hj.trans_le suffix)) falseStart

theorem test_soundness (bounded : Bounded f s ops) (claim : ℕ → Fn V K)
    (R : ℕ → Point V K → K[X]) (len : ops.length ≤ s)
    (fieldSize : 8 * s ^ 2 ≤ Fintype.card K)
    (hr : ∀ j < ops.length, ∀ x, (R j x).natDegree ≤ s)
    {x : Point V K} (falseStart : claim ops.length x ≠ run f ops x) :
    8 * (test f ops claim R).count ops.length x ≤ Fintype.card K ^ ops.length := by
  exact suffix_soundness bounded claim R le_rfl len fieldSize hr (x := x)
    (by simpa only [truth_full] using falseStart)

theorem suffix_honest (bounded : Bounded f s ops) (R : ℕ → Point V K → K[X])
    (suffix : m ≤ ops.length) (sites : Finset K) (many : s < sites.card)
    (hr : ∀ j < m, ∀ x, (R j x).natDegree ≤ s)
    (agree : ∀ j < m, ∀ x, ∀ a ∈ sites, (R j x).eval a = truth f ops j (step ops j x a))
    (x : Point V K) (u : Fin m → K) :
    (test f ops (truth f ops) R).accepts m x u := by
  obtain ⟨P, hp, he, recP⟩ := truth_lines bounded
  exact SuffixTest.honest_interpolation (step ops) (op ops) (truth f ops) R P
    sites many hr (fun j _ => hp j) (fun j _ => he j)
    (fun j hj => recP j (hj.trans_le suffix)) agree x u

end Jet.Chain
