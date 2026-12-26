import Jet.Trace
import Jet.Unary
import Front.Exact

/-! Use the selected binary words of the unary hierarchy to defeat every short
reader for the same succinct satisfiability problem. No circuit upper bound
is needed for completeness on instances whose checker wires are easy. -/

namespace Jet

open Front Cslib Cslib.Circuits SumsOfProducts Filter Cslib.Complexity
open Cslib.Encoding Cslib.Circuits.Boolean Cslib.Logic.PL Turing.MultiTapeTM

def Selected (S : Source) (u : ℕ → List Bool) : Prop :=
  (∀ h, (u h).length = h) ∧ ComputableInPolyTime u encUnary encBits ∧
  ∀ V : ShortVerifier, ∀ N, ∃ h ≥ N, ¬ (u h ∈ S.H ↔ u h ∈ V.language)

theorem selected_source : ∃ (S : Source) (u : ℕ → List Bool), Selected S u := by
  obtain ⟨e, he⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨b, hb⟩ := he e le_rfl
  have hh := hb b le_rfl
  obtain ⟨c, _, reduce⟩ := CookLevin.Quasilinear.exists_circuitSuccinctReduction
  obtain ⟨q, r, D, hq, hr, hd, hqb, hrb, hs, hv⟩ := reduce hh
  let S : Source := ⟨_, e, c, q, r, D, hh,
    fun _ hB => exists_length_ge_fineExpLazyDiagonal_disagree e b hB,
    hq, hr, hd, hqb, hrb, hs, hv⟩
  exact ⟨S, Unary.input b, Unary.length_input b, Unary.input_time b,
    fun V N => Unary.disagree_selected e b (V.small e) N⟩

/- The private padding argument from Front.Encode, applied here to individual
semantic wire bounds in place of the global circuit hypothesis. -/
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

theorem trace_data (d : ℕ) : ∀ᶠ p : ℕ in atTop,
    ∀ C : Circuit signature p 1, TraceDepth C (d * (Nat.log 2 p + 1)) →
    (∀ z o, C.eval interpretation z o = false) →
    ∃ T : WireTables C (layoutAt p), valid C (layoutAt p) T := by
  filter_upwards [disjoint_at_scale (2 * (d : ℝ)), eventually_ge_atTop 2] with p hp large
  intro C hd out
  have get (w : Wire p C.size) : ∃ a : Table (layoutAt p) (2 ^ ((blockCount p)^2)),
      ∀ z, readTable a z = bitInt (C.program.trace interpretation (toBool z) w) := by
    obtain ⟨D, hD, read⟩ := hd w
    have low := witness_hasDepth D (fun i => i) hD le_rfl large
    obtain ⟨N, g, hN, hg, eq⟩ := integral_representation (hp _ low _ (layoutAt_spec p).1)
    obtain ⟨a, ha⟩ := encode_rows (B := layoutAt p) (by unfold blockCount; positivity) hN g hg
    refine ⟨a, fun z => (ha z).trans ((eq ℤ z).symm.trans ?_)⟩
    change asBit ℤ (if D.eval interpretation (toBool z) 0 then 1 else 0) = _
    rw [read]
    cases htrace : C.program.trace interpretation (toBool z) w <;> simp [bitInt, asBit, htrace]
  choose T ht using get
  exact ⟨T, (valid_iff C _ T).mpr ⟨fun z => funext fun w => ht w z, out⟩⟩

/-- A fixed finite size budget for unfolding a logarithmic-depth witness. -/
theorem witness_budget (d : ℕ) : ∃ s : Polynomial ℕ,
    ∀ n : ℕ, 2 ^ (d * (Nat.log 2 n + 1)) ≤ s.eval n := by
  refine ⟨((Polynomial.X + 1) * 2) ^ d, fun n => ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [Nat.mul_comm d, pow_mul, pow_succ]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_right
  by_cases h : n = 0
  · simp [h]
  exact (Nat.pow_log_le_self 2 h).trans (Nat.le_succ n)

end Jet
