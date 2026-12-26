import Jet.ClauseChain
import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF

/-! # From a bounded-width CNF to a signed three-slot matrix -/

namespace Jet.Chain

open Cslib.Logic.PL

private def padLiteral (c : Clause ℕ) (i : Fin 3) : Literal ℕ :=
  if h : i.val < c.length then List.get c ⟨i.val,h⟩
  else if h : 0 < c.length then List.get c ⟨0,h⟩ else (0, false)

private theorem padLiteral_iff (c : Clause ℕ) (ok : 0 < c.length ∧ c.length ≤ 3)
    (l : Literal ℕ) : (∃ i, padLiteral c i = l) ↔ l ∈ c := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.val < c.length
    · rw [padLiteral, dif_pos h]
      exact List.getElem_mem h
    · rw [padLiteral, dif_neg h, dif_pos ok.1]
      exact List.getElem_mem ok.1
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    refine ⟨⟨i, hi.trans_le ok.2⟩, ?_⟩
    simp only [padLiteral, dif_pos hi, List.get_eq_getElem]

/-- Repeat the first literal of a short nonempty clause to fill its unused slots.
An empty clause is handled separately by `rounds_empty`. -/
def padCNF {V : Type} (e : ℕ → V) (φ : CNF ℕ) : Fin φ.length → Fin 3 → V × Bool :=
  fun j i ↦
    let l := padLiteral (φ.get j) i
    (e l.1, l.2)

theorem pad_eval {V : Type} [DecidableEq V] (e : ℕ → V) (φ : CNF ℕ)
    (valid : ∀ c ∈ φ, 0 < c.length ∧ c.length ≤ 3) (σ : V → Bool) :
    matrix (padCNF e φ) σ = (QBF.ofCNF φ).eval (σ ∘ e) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [matrix, decide_eq_true_eq]
  simp only [satisfies, QBF.eval_ofCNF, CNF.eval_eq_true_iff,
    Clause.eval_eq_true_iff]
  constructor
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨i, hi⟩ := h j
    refine ⟨padLiteral (φ.get j) i, ?_, hi⟩
    exact (padLiteral_iff _ (valid _ (List.get_mem φ j)) _).mp ⟨i, rfl⟩
  · intro h j
    have mem := List.get_mem φ j
    obtain ⟨l, hl, hv⟩ := h _ mem
    obtain ⟨i, rfl⟩ := (padLiteral_iff _ (valid _ mem) l).mpr hl
    exact ⟨i, hv⟩

/-- An empty disjunction keeps the matrix false under every quantifier prefix. -/
theorem rounds_empty (rs : List (ℕ × ℕ)) (φ : CNF ℕ) (bad : [] ∈ φ) (σ : ℕ → Bool) :
    (QBF.rounds rs (QBF.ofCNF φ)).eval σ = false := by
  induction rs generalizing σ with
  | nil =>
    change (QBF.ofCNF φ).eval σ = false
    rw [QBF.eval_ofCNF]
    apply Bool.eq_false_iff.mpr
    intro h
    exact Bool.false_ne_true ((CNF.eval_eq_true_iff σ φ).mp h [] bad)
  | cons p rs ih =>
    simp only [QBF.rounds, List.foldr_cons] at ih ⊢
    simp [QBF.eval_ex, QBF.eval_all, ih]

end Jet.Chain
