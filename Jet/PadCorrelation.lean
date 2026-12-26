import Jet.CorrelationTransfer
import Jet.Pack
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Recovering a correlated predictor by fixing an unused suffix -/

namespace Jet

open Cslib Cslib.Circuits Cslib.Circuits.Boolean SumsOfProducts
open scoped BigOperators

private theorem easy_fix_suffix {n r d : ℕ} {g : BooleanFunction (n + r)}
    (hg : Easy g d) (y : BitString r) :
    Easy (fun x : BitString n ↦ g (Fin.append x y)) (d + 1) := by
  obtain ⟨C, hd, he⟩ := hg
  let ρ := appendInputs (n := n) y
  refine ⟨C.comp (substituteCircuit ρ),
    (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd (depth_substituteCircuit_le ρ)), ?_⟩
  intro x
  rw [Circuit.eval_comp, eval_substituteCircuit ρ x, he]
  exact congrArg g (substitute_appendInputs y x)

/-- Fix the unused inputs of the predictor while preserving a strict correlation threshold. -/
theorem pad_correlation {n r d : ℕ} {a : ℝ} {f : BooleanFunction n}
    {g : BooleanFunction (n + r)} (hg : Easy g d)
    (hc : a < correlation
      (binaryPredictor (fun x : BitString (n + r) ↦ f (fun i ↦ x (Fin.castAdd r i))))
      (binaryPredictor g)) :
    ∃ g' : BooleanFunction n, Easy g' (d + 1) ∧
      a < correlation (binaryPredictor f) (binaryPredictor g') := by
  let score (z : Fin (n + r) → 𝔽₂) : ℝ :=
    if binaryPredictor (fun x : BitString (n + r) ↦ f (fun i ↦ x (Fin.castAdd r i))) z =
        binaryPredictor g z then 1 else -1
  let e : ((Fin n → 𝔽₂) × (Fin r → 𝔽₂)) ≃ (Fin (n + r) → 𝔽₂) := Fin.appendEquiv n r
  have split : (𝔼 z, score z) =
      𝔼 y : Fin r → 𝔽₂, 𝔼 x : Fin n → 𝔽₂, score (Fin.append x y) := by
    rw [← Fintype.expect_equiv e (fun p ↦ score (Fin.append p.1 p.2)) score (fun _ ↦ rfl),
      Fintype.expect_prod_type, Finset.expect_comm]
  by_contra hnone
  apply not_le_of_gt hc
  change |𝔼 z, score z| ≤ a
  rw [split]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_)
  let bits : BitString r := fun j ↦ decide (y j = 1)
  have decode (x : Fin n → 𝔽₂) :
      (fun j ↦ decide (Fin.append x y j = 1)) = Fin.append (fun i ↦ decide (x i = 1)) bits := by
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [bits]
  have bound : correlation (binaryPredictor f)
      (binaryPredictor (fun x : BitString n ↦ g (Fin.append x bits))) ≤ a :=
    le_of_not_gt fun h ↦ hnone ⟨_, easy_fix_suffix hg bits, h⟩
  simp only [correlation, score, binaryPredictor, Fin.append_left, decode] at bound ⊢
  exact bound

end Jet
