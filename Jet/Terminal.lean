import Jet.Chain

/-! # A degree-four terminal for universally selected clauses -/

namespace Jet.Chain

open Polynomial

variable {V C K : Type} [Field K]

private def missed {R : Type} [CommRing R] (x : Point (V ⊕ C) R) (l : V × Bool) : R :=
  if l.2 then 1 - x (.inl l.1) else x (.inl l.1)

/-- The sign is the value required for the literal to hold. -/
def satisfies (A : C → Fin 3 → V × Bool) (σ : V → Bool) : Prop :=
  ∀ j, ∃ i, σ (A j i).1 = (A j i).2

variable [Fintype C]

/-- One selector per clause avoids multiplying together all the clauses. -/
def terminal (A : C → Fin 3 → V × Bool) : Fn (V ⊕ C) K :=
  fun x ↦ 1 - ∑ j, x (.inr j) * ∏ i, missed x (A j i)

theorem terminal_degree (A : C → Fin 3 → V × Bool) :
    Degree (terminal A : Fn (V ⊕ C) K) 4 := by
  intro x y
  let p (v : V ⊕ C) : K[X] := Polynomial.C (x v) + Polynomial.C (y v) * X
  have hp (v) : (p v).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hl (l : V × Bool) : (missed p l).natDegree ≤ 1 := by
    unfold missed
    split
    · exact (natDegree_sub_le _ _).trans (max_le (by simp) (hp _))
    · exact hp _
  have hc (j) : (∏ i, missed p (A j i)).natDegree ≤ 3 := by
    refine (natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_sum fun i _ ↦ hl (A j i)).trans (by simp)
  refine ⟨1 - ∑ j, p (.inr j) * ∏ i, missed p (A j i), ?_, ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      natDegree_mul_le.trans (Nat.add_le_add (hp (.inr j)) (hc j))
  · intro a
    have coord (v) : (p v).eval a = line x y a v := by simp [p, line]
    have lit (l : V × Bool) : (missed p l).eval a = missed (line x y a) l := by
      cases h : l.2 <;> simp [missed, h, coord]
    simp only [terminal, eval_sub, eval_one, eval_finsetSum, eval_mul, eval_prod, lit, coord]

private theorem clause_embed (A : C → Fin 3 → V × Bool) (σ : V ⊕ C → Bool) (j : C) :
    (∏ i, missed (embed (K := K) σ) (A j i)) =
      if ∃ i, σ (.inl (A j i).1) = (A j i).2 then 0 else 1 := by
  have lit (i) : missed (embed (K := K) σ) (A j i) =
      if σ (.inl (A j i).1) = (A j i).2 then 0 else 1 := by
    cases h : σ (.inl (A j i).1) <;> cases g : (A j i).2 <;> simp [missed, embed, h, g]
  split
  next h =>
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((lit i).trans (if_pos hi))
  next h =>
    exact Finset.prod_eq_one fun i _ ↦ (lit i).trans (if_neg fun hi ↦ h ⟨i, hi⟩)

variable [DecidableEq C]

/-- A selector supported on a single violated clause detects it over any field. -/
theorem terminal_all_iff (A : C → Fin 3 → V × Bool) (σ : V → Bool) :
    (∀ τ : C → Bool, terminal A (embed (K := K) (Sum.elim σ τ)) = 1) ↔ satisfies A σ := by
  constructor
  · intro h j
    by_contra bad
    have eq := h (fun k ↦ decide (k = j))
    unfold terminal at eq
    rw [Finset.sum_eq_single j] at eq
    · rw [clause_embed] at eq
      simp [embed, bad] at eq
    · intro k _ hkj
      simp [embed, hkj]
    · simp
  · intro h τ
    unfold terminal
    rw [Finset.sum_eq_zero]
    · exact sub_zero _
    intro j _
    rw [clause_embed]
    simp [h j]

private theorem sum_bits [CharP K 2] (f : C → K) (hf : ∀ j, f j = 0 ∨ f j = 1)
    (s : Finset C) : (∑ j ∈ s, f j) = 0 ∨ (∑ j ∈ s, f j) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    rcases hf j with hx | hx <;> rcases ih with hy | hy <;>
      simp [hx, hy, CharTwo.add_self_eq_zero]

/-- In characteristic two the selected violations contribute their parity. -/
theorem terminal_bit [CharP K 2] (A : C → Fin 3 → V × Bool) (σ : V ⊕ C → Bool) :
    terminal A (embed (K := K) σ) = 0 ∨ terminal A (embed (K := K) σ) = 1 := by
  let x := embed (K := K) σ
  let f (j : C) := x (.inr j) * ∏ i, missed x (A j i)
  have hf (j) : f j = 0 ∨ f j = 1 := by
    unfold f x
    rw [clause_embed]
    split <;> cases h : σ (.inr j) <;> simp [embed, h]
  change (1 - ∑ j, f j) = 0 ∨ (1 - ∑ j, f j) = 1
  rcases sum_bits f hf Finset.univ with h | h <;> simp [h]

end Jet.Chain
