import Front.Data

namespace Front
open SumsOfProducts Cslib Cslib.Circuits Filter

/-- Fill hidden coordinates with zero and pad the remaining rows with false. -/
private theorem encode_rows {p K N M : ℕ} {B : Fin K → Set (Fin p)} (hK : 0 < K)
    (hN : N ≤ M) (g : Fin N → Fin K → BoolFun (Fin p))
    (hg : ∀ j i, Ignores (g j i) (B i)) :
    ∃ a : Table B M, ∀ z, readTable a z = ∑ j, ∏ i, asBit ℤ (g j i z) := by
  classical
  let fill (i : Fin K) (v : Visible (B i)) : Fin p → 𝔽₂ :=
    fun t ↦ if ht : t ∉ B i then v ⟨t, ht⟩ else 0
  have mask (j : Fin N) (i : Fin K) (z : Fin p → 𝔽₂) :
      g j i (fill i (restrictTo (B i) z)) = g j i z := by
    apply hg j i
    intro t ht
    change t ∉ B i at ht
    simp only [fill, dif_pos ht, restrictTo]
  let e : Fin N → Fin M := Fin.castLE hN
  have inj : Function.Injective e := by
    intro i j hij
    have hval := congrArg Fin.val hij
    exact Fin.ext hval
  let a : Table B N := fun j i v ↦ decide (g j i (fill i v) = 1)
  let b : Table B M := Function.extend e a (fun _ _ _ ↦ false)
  refine ⟨b, fun z ↦ ?_⟩
  unfold readTable
  symm
  refine Fintype.sum_of_injective e inj _ _ ?_ ?_
  · intro j hj
    have pad : b j = fun _ _ ↦ false :=
      Function.extend_apply' (f := e) a (fun _ _ _ ↦ false) j hj
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hK⟩ : Fin K)) ?_
    simp [pad, bitInt]
  · intro j
    have row : b (e j) = a j := inj.extend_apply a (fun _ _ _ ↦ false) j
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [row, a, mask, bitInt, asBit]

theorem table_complete (h : Collapse) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∀ᶠ p : ℕ in atTop, ∀ {m : ℕ} (C : Circuit Boolean.signature p m), C.size ≤ s p →
      ∀ B : Fin (blockCount p) → Set (Fin p), DisjointBlocks B → 0 < blockCount p →
        ∀ w : Wire p C.size, ∃ g : Table B (2 ^ ((blockCount p) ^ 2)), ∀ z,
          readTable g z = bitInt (C.program.trace Boolean.interpretation
            (fun i ↦ decide (z i = 1)) w) := by
  filter_upwards [all_wire_tables h s hs] with p hp
  intro m C small B disj hK w
  obtain ⟨N, g, hN, hg, eq⟩ := hp C small w B disj
  obtain ⟨a, ha⟩ := encode_rows (B := B) hK hN g hg
  exact ⟨a, fun z ↦ (ha z).trans (eq ℤ z).symm⟩

end Front
