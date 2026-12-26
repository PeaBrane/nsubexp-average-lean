import Jet.Prefix
import Jet.Terminal
import Jet.Linearize

/-! A prenex formula with signed three-literal clauses gives an explicit
arithmetic chain. Appending selector quantifiers makes the terminal
degree independent of the number of clauses. -/
namespace Jet.Chain

variable {V C K : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    [Field K] [CharP K 2]

def liftStage (o : Stage V) : Stage (V ⊕ C) := (o.1,Sum.inl o.2)

def clauseStages (xs : List (V ⊕ C)) (cs : List C) (os : List (Stage V)) :=
  schedule xs (os.map liftStage ++ cs.map (fun c => (.all,Sum.inr c)))

theorem clause_length (xs : List (V ⊕ C)) (cs : List C) (os : List (Stage V)) :
    (clauseStages xs cs os).length =
      xs.length + (os.length + cs.length) * (xs.length + 1) := by
  simp only [clauseStages,schedule_length,List.length_append,List.length_map]

private theorem lift_bitRun (os : List (Stage V)) (tail : List (Stage (V ⊕ C)))
    (g : ((V ⊕ C) → Bool) → Bool) (b : (V → Bool) → Bool)
    (ok : ∀ σ, bitRun g tail σ = b (fun i => σ (.inl i))) (σ : (V ⊕ C) → Bool) :
    bitRun g (os.map liftStage ++ tail) σ = bitRun b os (fun i => σ (.inl i)) := by
  induction os generalizing σ with
  | nil => exact ok σ
  | cons o os ih =>
    rcases o with ⟨o,v⟩
    have proj (a : Bool) :
        (fun i => Function.update σ (.inl v) a (.inl i)) =
          Function.update (fun i => σ (.inl i)) v a := by
      funext i
      by_cases h : i = v <;> simp [h]
    cases o <;> simp only [List.map_cons,List.cons_append,liftStage,bitRun,ih,proj]

variable (A : C → Fin 3 → V × Bool)

open scoped Classical in
noncomputable def matrix (σ : V → Bool) : Bool := decide (satisfies A σ)

theorem clause_eval (xs : List (V ⊕ C)) (cs : List C) (covers : ∀ c, c ∈ cs)
    (os : List (Stage V)) (σ : (V ⊕ C) → Bool) :
    run (terminal A : Fn (V ⊕ C) K) (clauseStages xs cs os) (embed σ) =
      if bitRun (matrix A) os (fun v => σ (.inl v)) then 1 else 0 := by
  classical
  let g (z : (V ⊕ C) → Bool) := decide (terminal A (embed (K := K) z) = 1)
  have bit (z) : terminal A (embed (K := K) z) = if g z then 1 else 0 := by
    rcases terminal_bit (K := K) A z with h | h <;> simp [g, h]
  let tail : List (Stage (V ⊕ C)) := cs.map (fun c => (.all, Sum.inr c))
  have ok (z : (V ⊕ C) → Bool) : bitRun g tail z = matrix A (fun v => z (.inl v)) := by
    apply Bool.eq_iff_iff.mpr
    unfold tail
    rw [selector_all cs covers g z]
    simp only [matrix, g, decide_eq_true_eq]
    exact terminal_all_iff (K := K) A _
  unfold clauseStages
  rw [schedule_boolean (g := g) bit, lift_bitRun os tail g (matrix A) ok]

/-- The chain contains all quantifiers and all linearization steps.
Every intermediate function has degree at most s on *all* affine lines. -/
theorem clause_chain (xs : List (V ⊕ C)) (allVars : ∀ i, i ∈ xs)
    (cs : List C) (allClauses : ∀ c, c ∈ cs) (os : List (Stage V))
    (s : ℕ) (room : max 4 (2 * xs.length) + xs.length ≤ s) :
    let stages := clauseStages xs cs os
    let f := (terminal A : Fn (V ⊕ C) K)
    stages.length = xs.length + (os.length + cs.length) * (xs.length + 1) ∧
    Bounded f s stages ∧ Degree (run f stages) xs.length ∧
    ∀ σ : (V ⊕ C) → Bool, run f stages (embed σ) =
      if bitRun (matrix A) os (fun v => σ (.inl v)) then 1 else 0 := by
  have h := schedule_bounded xs allVars (terminal_degree (K := K) A) room
    (os.map liftStage ++ cs.map (fun c => (.all, Sum.inr c)))
  exact ⟨clause_length xs cs os, h.1, h.2, clause_eval A xs cs allClauses os⟩

end Jet.Chain
