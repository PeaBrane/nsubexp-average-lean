module

public import Jet.ReconCost
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Cslib.Computability.Circuit.Boolean.Basic
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Reconstruction

/-! Finite Boolean circuits used for local field operations and sums. -/
public section
namespace Jet
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal

theorem any_circuit {n : ℕ} (f : BooleanFunction n) :
    ∃ C : Circuit signature n 1, C.depth ≤ 69*n + 75 ∧
      ∀ x, C.eval interpretation x 0 = f x := by
  obtain ⟨C,ok,low,_⟩ := dmBasis.exists_circuit_lt (le_refl n) f
  exact ⟨C,low,fun x => congrFun (ok x) 0⟩

theorem parity_circuit (n : ℕ) : ∃ C : Circuit signature n 1, C.depth ≤ parityCost n ∧
    ∀ x, C.eval interpretation x 0 = parity n x :=
  ⟨_,dmBasis.depth_parityCirc_le n,dmBasis.eval_parityCirc n⟩

theorem constant_circuit (n : ℕ) (b : Bool) :
    ∃ C : Circuit signature n 1, C.depth ≤ 1 ∧ ∀ x, C.eval interpretation x 0 = b :=
  ⟨dmBasis.constCircuit b,dmBasis.depth_constCircuit_le b,dmBasis.eval_constCircuit b⟩

end Jet
