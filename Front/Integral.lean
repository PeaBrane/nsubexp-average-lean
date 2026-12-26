import Blocks.Main

/-! Use disjointness to avoid cancellation when changing the coefficient ring. -/

noncomputable section
namespace Front

open SumsOfProducts Finset

variable {X : Type} {T : ℕ} {B : Fin T → Set X} {f : BoolFun X}

def asBit (R : Type) [Zero R] [One R] (z : 𝔽₂) : R := if z = 1 then 1 else 0

private theorem lift_prod (R : Type) [CommRing R] (g : Fin T → 𝔽₂) :
    asBit R (∏ i, g i) = ∏ i, asBit R (g i) := by
  by_cases all : ∀ i, g i = 1
  · simp [all, asBit]
  push Not at all
  obtain ⟨i, hi⟩ := all
  have hi0 : g i = 0 := (bit_cases _).resolve_right hi
  have h0 : asBit R (g i) = 0 := if_neg hi
  rw [prod_eq_zero (mem_univ i) hi0, prod_eq_zero (mem_univ i) h0]
  simp [asBit]

theorem integral_representation {b : ℕ}
    (h : IsDisjointSumOnBlocks B (b : ℝ) f) :
    ∃ (N : ℕ) (g : Fin N → Fin T → BoolFun X),
      N ≤ 2 ^ b ∧ (∀ j i, Ignores (g j i) (B i)) ∧
      ∀ (R : Type) [CommRing R] (x : X → 𝔽₂),
        asBit R (f x) = ∑ j, ∏ i, asBit R (g j i x) := by
  obtain ⟨N, g, bound, miss, sum, unique⟩ := h
  rw [Real.rpow_natCast] at bound
  refine ⟨N, g, by exact_mod_cast bound, miss, ?_⟩
  intro R _ x
  simp_rw [← lift_prod]
  rw [sum x]
  by_cases nz : ∃ j, ∏ i, g j i x = 1
  · obtain ⟨j, one⟩ := nz
    have other (k : Fin N) (hne : k ≠ j) : ∏ i, g k i x = 0 :=
      (bit_cases _).resolve_right (fun hk => hne (unique x k j hk one))
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => other k hk)]
    symm
    apply sum_eq_single_of_mem j (mem_univ j)
    intro k _ hk
    simp [other k hk, asBit]
  · push Not at nz
    have zero (j : Fin N) : ∏ i, g j i x = 0 := (bit_cases _).resolve_right (nz j)
    simp [zero, asBit]

end Front
