import Jet.ChainTest
import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Algebra.Polynomial.Degree

/-! A canonical line for every tuple, including dishonest ones. -/
namespace Jet.Chain
open Polynomial Finset

variable {V K : Type} [DecidableEq V] [Field K] {s m : ℕ}

noncomputable def atSites (sites : Fin (s+1) ↪ K) (ops : List (Stage V))
    (claim : ℕ → Fn V K) (j : ℕ) (x : Point V K) : K[X] :=
  Lagrange.interpolate univ sites (fun i => claim j (step ops j x (sites i)))

theorem atSites_degree (sites : Fin (s+1) ↪ K) (ops : List (Stage V))
    (claim : ℕ → Fn V K) (j : ℕ) (x : Point V K) :
    (atSites sites ops claim j x).natDegree ≤ s := by
  unfold atSites
  simpa only [card_univ,Fintype.card_fin,Nat.add_sub_cancel] using
    Polynomial.natDegree_le_pred_of_degree_lt
      (Lagrange.degree_interpolate_lt (s := univ)
        (fun i => claim j (step ops j x (sites i))) sites.injective.injOn)

theorem atSites_eval (sites : Fin (s+1) ↪ K) (ops : List (Stage V))
    (claim : ℕ → Fn V K) (j : ℕ) (x : Point V K) (a : K) :
    (atSites sites ops claim j x).eval a =
      ∑ i, claim j (step ops j x (sites i)) * (Lagrange.basis univ sites i).eval a := by
  simp [atSites, Lagrange.interpolate_apply, eval_finsetSum]

theorem honest_sites [Fintype K] {f : Fn V K} {ops : List (Stage V)}
    (sites : Fin (s+1) ↪ K) (bounded : Bounded f s ops) (suffix : m ≤ ops.length)
    (x : Point V K) (u : Fin m → K) :
    (test f ops (truth f ops) (atSites sites ops (truth f ops))).accepts m x u := by
  classical
  apply suffix_honest bounded _ suffix (univ.image sites)
  · rw [card_image_of_injective _ sites.injective,card_univ,Fintype.card_fin]
    omega
  · exact fun j _ => atSites_degree sites ops _ j
  · intro j _ y a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact Lagrange.eval_interpolate_at_node
      (fun i => truth f ops j (step ops j y (sites i))) sites.injective.injOn hi

end Jet.Chain
