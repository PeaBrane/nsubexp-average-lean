import Front.Wires
import Front.GateRank

namespace Front
open Cslib Cslib.Circuits Filter SumsOfProducts

/-- Specialize the shared wire decompositions to integer-valued traces. -/
theorem trace_rank (h : Collapse) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∀ᶠ p : ℕ in atTop, ∀ {m : ℕ} (C : Circuit Boolean.signature p m), C.size ≤ s p →
      ∀ B : Fin (blockCount p) → Set (Fin p), DisjointBlocks B → ∀ w : Wire p C.size,
        Few B (2 ^ ((blockCount p) ^ 2)) (fun z ↦
          bitInt (C.program.trace Boolean.interpretation (fun i ↦ decide (z i = 1)) w)) := by
  filter_upwards [all_wire_tables h s hs] with p hp
  intro m C small B disj w
  obtain ⟨N, g, hN, hg, eq⟩ := hp C small w B disj
  refine ⟨N, hN, fun j i z ↦ asBit ℤ (g j i z), ?_, fun z ↦ eq ℤ z⟩
  intro j i x y hxy
  exact congrArg (asBit ℤ) (@hg j i x y hxy)

end Front
