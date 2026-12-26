import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.WilliamsNCAndPPoly
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31

/-!
Binary inputs are retained throughout. The diagonal language and the reduction
come from CSLib Frontier. No unary hierarchy or promise on the inputs is used.
-/

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Logic.PL Filter

noncomputable section

abbrev Collapse : Prop :=
  ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC 1

structure Source where
  H : Set (List Bool)
  e : ℕ
  c : ℕ
  q : List Bool → ℕ
  r : List Bool → ℕ
  D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))
  member : H ∈ NTIME encBits (fun n => 2 ^ n)
  disagree : ∀ B ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)),
    ∀ N : ℕ, ∃ x : List Bool, N ≤ x.length ∧ ¬ (x ∈ H ↔ x ∈ B)
  qtime : ComputableInPolyTime q encBits encUnary
  rtime : ComputableInPolyTime r encBits encUnary
  dtime : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode
  qbound : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2)
  rbound : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2)
  size : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c
  correct : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable

theorem source_exists : Nonempty Source := by
  obtain ⟨e, he⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨b, hb⟩ := he e le_rfl
  have hh := hb b le_rfl
  obtain ⟨c, _, reduce⟩ := CookLevin.Quasilinear.exists_circuitSuccinctReduction
  obtain ⟨q, r, D, hq, hr, hd, hqb, hrb, hs, hv⟩ := reduce hh
  exact ⟨⟨_, e, c, q, r, D, hh,
    fun _ hB => exists_length_ge_fineExpLazyDiagonal_disagree e b hB,
    hq, hr, hd, hqb, hrb, hs, hv⟩⟩

namespace Source

variable (S : Source)

def width (x : List Bool) := x.length + S.c * Nat.log 2 (x.length + 2)

theorem length_le (x : List Bool) : x.length ≤ S.width x := Nat.le_add_right _ _

def accepts (x : List Bool) (w : (Fin (S.r x) → Bool) → Bool) : Prop :=
  (SuccinctVerifier.toCNF (S.D x)).eval w = true

theorem easy (h : Collapse) :
    ∃ (d : ℕ) (s : Polynomial ℕ), ∀ x ∈ S.H,
      ∃ W : Circuit Boolean.signature (S.r x) 1,
        S.accepts x (fun y => W.eval Boolean.interpretation y 0) ∧
        W.size ≤ s.eval x.length ∧ W.depth ≤ d * (Nat.log 2 x.length + 1) := by
  obtain ⟨d, s, hs⟩ := AlgorithmsToLowerBounds.exists_poly_NC_witness_of_NEXP_subset_NC
    (k := 1) h S.D S.qtime S.rtime S.dtime
  refine ⟨d, s, fun x hx => ?_⟩
  obtain ⟨W, hw, hz, ht⟩ := hs x ((S.correct x).mp hx)
  rw [pow_one] at ht
  exact ⟨W, hw, hz, ht⟩

/-- Capture and soundness are required only at sufficiently large lengths. -/
def Covered (test : ∀ x, ((Fin (S.r x) → Bool) → Bool) → Prop) : Prop :=
  ∃ B ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (S.e + 1)),
    ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length →
      (x ∈ B → x ∈ S.H) ∧ ((∃ w, S.accepts x w ∧ test x w) → x ∈ B)

theorem resists {test : ∀ x, ((Fin (S.r x) → Bool) → Bool) → Prop}
    (cover : S.Covered test) (m : ℕ) :
    ∃ x : List Bool, m ≤ x.length ∧ x ∈ S.H ∧ ∀ w, S.accepts x w → ¬ test x w := by
  obtain ⟨B, hB, N, hN⟩ := cover
  obtain ⟨x, hx, diff⟩ := S.disagree B hB (max m N)
  obtain ⟨hm, hn⟩ := max_le_iff.mp hx
  obtain ⟨sound, capture⟩ := hN x hn
  have yes : x ∈ S.H := by
    by_contra no
    exact diff ⟨fun h => (no h).elim, sound⟩
  refine ⟨x, hm, yes, fun w hw pass => ?_⟩
  exact diff ⟨fun _ => capture ⟨w, hw, pass⟩, sound⟩

end Source
end
end Front
