import Jet.Chain
import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF

/-! Finite coordinates for an alternating prefix with arbitrary natural-number names. -/

namespace Jet.Chain

open Cslib.Logic.PL

def names (rs : List (ℕ × ℕ)) : List ℕ := rs.flatMap fun p => [p.1, p.2]

theorem names_length (rs : List (ℕ × ℕ)) : (names rs).length = 2 * rs.length :=
  QBF.length_roundVars rs

/-- Every name outside the prefix maps to the extra coordinate. -/
def code (rs : List (ℕ × ℕ)) (i : ℕ) : Fin ((names rs).length + 1) :=
  ⟨(names rs).idxOf i, Nat.lt_succ_of_le List.idxOf_le_length⟩

theorem code_inj_of_mem {rs : List (ℕ × ℕ)} {i j : ℕ}
    (hi : i ∈ names rs) (h : code rs j = code rs i) : j = i := by
  have he : (names rs).idxOf i = (names rs).idxOf j := congrArg Fin.val h.symm
  exact ((List.idxOf_inj hi).mp he).symm

private theorem update_comp_code {rs : List (ℕ × ℕ)} {i : ℕ} (hi : i ∈ names rs)
    (σ : Fin ((names rs).length + 1) → Bool) (b : Bool) :
    Function.update σ (code rs i) b ∘ code rs = Function.update (σ ∘ code rs) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · have hne : code rs j ≠ code rs i := fun eq => h (code_inj_of_mem hi eq)
    simp only [Function.comp_apply, Function.update_of_ne hne, Function.update_of_ne h]

def quantifiers (rs : List (ℕ × ℕ)) : List (Stage (Fin ((names rs).length + 1))) :=
  rs.flatMap fun p => [(.ex, code rs p.1), (.all, code rs p.2)]

theorem quantifiers_length (rs : List (ℕ × ℕ)) :
    (quantifiers rs).length = 2 * rs.length := by
  simp [quantifiers, List.length_flatMap, List.map_const', Nat.mul_comm]

/-- Updating a quantified name commutes with the coding map, so the matrix need only
agree on assignments pulled back from the finite coordinates. -/
theorem dense_eval (rs : List (ℕ × ℕ)) (φ : QBF ℕ)
    (g : (Fin ((names rs).length + 1) → Bool) → Bool)
    (ok : ∀ σ, g σ = φ.eval (σ ∘ code rs)) (σ : Fin ((names rs).length + 1) → Bool) :
    bitRun g (quantifiers rs) σ = (QBF.rounds rs φ).eval (σ ∘ code rs) := by
  let pair (p : ℕ × ℕ) : List (Stage (Fin ((names rs).length + 1))) :=
    [(.ex, code rs p.1), (.all, code rs p.2)]
  have aux (qs : List (ℕ × ℕ)) : (∀ p ∈ qs, p ∈ rs) →
      ∀ τ : Fin ((names rs).length + 1) → Bool,
      bitRun g (qs.flatMap pair) τ = (QBF.rounds qs φ).eval (τ ∘ code rs) := by
    induction qs with
    | nil => exact fun _ τ => ok τ
    | cons p qs ih =>
      intro sub τ
      have hp := sub p List.mem_cons_self
      have hi : p.1 ∈ names rs := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have hj : p.2 ∈ names rs := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have rest := ih (fun q hq => sub q (List.mem_cons.mpr (Or.inr hq)))
      change bitRun g ((.ex, code rs p.1) :: (.all, code rs p.2) :: qs.flatMap pair) τ =
        (QBF.ex p.1 (QBF.all p.2 (QBF.rounds qs φ))).eval (τ ∘ code rs)
      simp only [bitRun, rest, update_comp_code hi, update_comp_code hj,
        QBF.eval_ex, QBF.eval_all]
  exact aux rs (fun _ h => h) σ

end Jet.Chain
