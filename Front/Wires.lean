import Front.Every
import Front.Integral

namespace Front
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter SumsOfProducts

/-- For each fixed polynomial size bound, the same threshold works for all
internal and output wires. Each choice of factors works in every coefficient ring. -/
theorem all_wire_tables (h : Collapse) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∀ᶠ p : ℕ in atTop, ∀ {m : ℕ} (C : Circuit Boolean.signature p m), C.size ≤ s p →
      ∀ w : Wire p C.size, ∀ B : Fin (blockCount p) → Set (Fin p), DisjointBlocks B →
        ∃ (N : ℕ) (g : Fin N → Fin (blockCount p) → BoolFun (Fin p)),
          N ≤ 2 ^ ((blockCount p) ^ 2) ∧ (∀ j i, Ignores (g j i) (B i)) ∧
          ∀ (R : Type) [CommRing R] (z : Fin p → 𝔽₂),
            (if C.program.trace Boolean.interpretation (fun i => decide (z i = 1)) w
              then (1 : R) else 0) = ∑ j, ∏ i, asBit R (g j i z) := by
  obtain ⟨d, hd⟩ := uniform_depth h s hs
  filter_upwards [disjoint_at_scale (2 * (d : ℝ)), eventually_ge_atTop 2] with p hp large
  intro m C small w B disj
  let f : BooleanFunction p := fun x => C.program.trace Boolean.interpretation x w
  let V : Circuit Boolean.signature p 1 := ⟨C.program, fun _ => w⟩
  have size : complexity Boolean.interpretation (single f) ≤ s p :=
    complexity_le_iff.mpr ⟨V, fun _ => rfl, small⟩
  obtain ⟨D, hD, depth⟩ := hd p f size
  have read (y : Fin p → Bool) : D.eval Boolean.interpretation y 0 = f y := congrFun (hD y) 0
  have low := witness_hasDepth D (fun i => i) depth le_rfl large
  obtain ⟨N, g, hN, hg, eq⟩ := integral_representation (hp _ low B disj)
  refine ⟨N, g, hN, hg, fun R _ z => ?_⟩
  rw [← eq R z, read]
  change (if f _ then (1 : R) else 0) = asBit R (if f _ then 1 else 0)
  cases f (fun i => decide (z i = 1)) <;> simp [asBit]

end Front
