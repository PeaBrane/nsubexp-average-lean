import Front.Transfer
import Front.Every
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma

namespace Front
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open SumsOfProducts Filter

namespace Source
variable (S : Source)

/-- A single witness must pass under every allowed change of address. -/
def readdressed (s : ℕ → ℕ) (x : List Bool) (w : BooleanFunction (S.r x)) : Prop :=
  ∀ A : Circuit Boolean.signature (S.width x) (S.r x), A.size ≤ s (S.width x) →
    passesTest (fun z : Fin (S.width x) → 𝔽₂ =>
      if w (A.eval Boolean.interpretation (fun i => decide (z i = 1))) then 1 else 0)

theorem robust_witness (h : Collapse) {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ m : ℕ, ∀ x : List Bool, m ≤ x.length → x ∈ S.H →
      ∃ w, S.accepts x w ∧ S.readdressed s x w := by
  obtain ⟨c, hc⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly
    (fun L hL => NC_subset_PPoly 1 (h L hL)) S.D S.qtime S.rtime S.dtime
  have hbound : PolynomiallyBounded (fun n => c * (n + 1) ^ c) := by fun_prop
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (every_small_passes h (fun n => s n + c * (n + 1) ^ c) (hs.add hbound))
  refine ⟨m, fun x large yes => ?_⟩
  obtain ⟨f, sat, comp⟩ := hc x ((S.correct x).mp yes)
  obtain ⟨W, eval, size⟩ := complexity_le_iff.mp comp
  refine ⟨f, sat, fun A small => ?_⟩
  refine hm (S.width x) (large.trans (S.length_le x))
    (fun u => f (A.eval Boolean.interpretation u)) ?_
  refine complexity_le_iff.mpr ⟨W.comp A, ?_, ?_⟩
  · intro u
    rw [Circuit.eval_comp, eval]
    rfl
  · rw [Circuit.size_comp]
    exact Nat.add_le_add small (size.trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (S.length_le x) 1) c)))

theorem transfer_of_readdressed_cover {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (cover : S.Covered (S.readdressed s)) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply separation_of_frontier
  intro h
  obtain ⟨N, hN⟩ := S.robust_witness h hs
  obtain ⟨x, hx, yes, resist⟩ := S.resists cover N
  obtain ⟨w, hw, pass⟩ := hN x hx yes
  exact resist w hw pass

end Source
end Front
