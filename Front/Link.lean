import Front.Source
import Front.Shallow

namespace Front

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Logic.PL Filter

open SumsOfProducts

noncomputable section

namespace Source

variable (S : Source)

/-- Ignore the surplus bits introduced to guarantee width at least |x|. -/
def table (x : List Bool) (w : (Fin (S.r x) → Bool) → Bool) :
    BoolFun (Fin (S.width x)) :=
  fun z ↦ if w (fun i ↦ decide (z (Fin.castLE (S.rbound x) i) = 1)) then 1 else 0

def test (x : List Bool) (w : (Fin (S.r x) → Bool) → Bool) :=
  passesTest (S.table x w)

theorem passes_of_collapse (h : Collapse) :
    ∃ m : ℕ, ∀ x : List Bool, m ≤ x.length → x ∈ S.H →
      ∃ w, S.accepts x w ∧ S.test x w := by
  obtain ⟨d, _, hs⟩ := S.easy h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (shallow_passes (2 * (d : ℝ)))
  refine ⟨max 2 N, fun x hx yes => ?_⟩
  obtain ⟨W, hw, _, hd⟩ := hs x yes
  obtain ⟨p2, pn⟩ := max_le_iff.mp (hx.trans (S.length_le x))
  refine ⟨_, hw, hN _ pn _ ?_⟩
  exact witness_hasDepth W (Fin.castLE (S.rbound x)) hd (S.length_le x) p2

/-- A cover of one fixed binary source suffices. -/
theorem noncollapse (cover : S.Covered S.test) : ¬ Collapse := by
  intro h
  obtain ⟨N, hN⟩ := S.passes_of_collapse h
  obtain ⟨x, hx, yes, resist⟩ := S.resists cover N
  obtain ⟨w, hw, pass⟩ := hN x hx yes
  exact resist w hw pass

end Source
end
end Front
