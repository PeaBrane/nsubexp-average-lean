import Blocks.Tables
import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Computability.Circuit.Unfolding

/-! A De Morgan witness circuit gives a shallow table after reindexing its inputs. -/

namespace Front

open SumsOfProducts Cslib.Circuits.Boolean

private def packBit (b : Bool) : 𝔽₂ := if b then 1 else 0

private theorem read_pack (b : Bool) : decide (packBit b = 1) = b := by
  cases b <;> simp [packBit]

private theorem pack_read (a : 𝔽₂) : packBit (decide (a = 1)) = a := by
  rcases bit_cases a with rfl | rfl <;> simp [packBit]

variable {r p : ℕ}

private theorem gate_depth {D : ℕ} (op : Cslib.Circuits.Boolean.Op)
    (f : Fin (signature.Arity op) → (Fin p → 𝔽₂) → Bool)
    (h : ∀ j, (fun z ↦ packBit (f j z)) ∈ ofDepth D) :
    (fun z ↦ packBit (interpretation op fun j ↦ f j z)) ∈ ofDepth (D + 1) := by
  cases op with
  | const b => exact const_mem_ofDepth (packBit b)
  | not =>
    simpa only [interpretation, read_pack] using
      gate_mem_ofDepth (fun u _ ↦ packBit (!(decide (u = 1)))) (h 0) (h 0)
  | and =>
    simpa only [interpretation, read_pack] using
      gate_mem_ofDepth (fun u v ↦ packBit (decide (u = 1) && decide (v = 1))) (h 0) (h 1)
  | or =>
    simpa only [interpretation, read_pack] using
      gate_mem_ofDepth (fun u v ↦ packBit (decide (u = 1) || decide (v = 1))) (h 0) (h 1)

private theorem formula_depth (F : Cslib.Circuits.Formula signature r) (e : Fin r → Fin p) :
    (fun z : Fin p → 𝔽₂ ↦ packBit (F.eval interpretation (fun i ↦ decide (z (e i) = 1)))) ∈
      ofDepth F.depth := by
  induction F with
  | input i =>
    simp only [Cslib.Circuits.Formula.eval_input, pack_read]
    exact var_mem_ofDepth (e i)
  | gate op args ih =>
    simp only [Cslib.Circuits.Formula.eval_gate, Cslib.Circuits.Formula.depth_gate]
    refine gate_depth op (fun j z ↦ (args j).eval interpretation (fun i ↦ decide (z (e i) = 1))) ?_
    intro j
    obtain ⟨φ, hφ, he⟩ := ih j
    exact ⟨φ, hφ.trans (Finset.le_sup (f := fun j ↦ (args j).depth) (Finset.mem_univ j)), he⟩

/-- Reindexing inputs, even with repeated coordinates, costs no extra depth. -/
theorem witness_depth (W : Cslib.Circuits.Circuit signature r 1) (e : Fin r → Fin p) :
    (fun z : Fin p → 𝔽₂ ↦
      if W.eval interpretation (fun i ↦ decide (z (e i) = 1)) 0 then (1 : 𝔽₂) else 0) ∈
      ofDepth W.depth := by
  have h := formula_depth (W.toFormula 0) e
  simp only [Cslib.Circuits.Circuit.eval_toFormula] at h
  obtain ⟨φ, hφ, he⟩ := h
  exact ⟨φ, hφ.trans (W.depth_toFormula_le 0), he⟩

/-- For at least two address bits, doubling the depth multiplier absorbs the additive one. -/
theorem witness_hasDepth {n d : ℕ} (W : Cslib.Circuits.Circuit signature r 1) (e : Fin r → Fin p)
    (hW : W.depth ≤ d * (Nat.log 2 n + 1)) (hn : n ≤ p) (hp : 2 ≤ p) :
    HasDepth (fun z : Fin p → 𝔽₂ ↦
      if W.eval interpretation (fun i ↦ decide (z (e i) = 1)) 0 then (1 : 𝔽₂) else 0)
      ((2 * d : ℝ) * Real.logb 2 p) := by
  refine hasDepth_of_mem (witness_depth W e) ?_
  have hlog : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 p := by
    have hpos : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le one_lt_two (by simpa using hp)
    have hmono := Nat.log_mono_right (b := 2) hn
    omega
  have bound : W.depth ≤ 2 * d * Nat.log 2 p := by
    rw [mul_comm 2 d, mul_assoc]
    exact hW.trans (Nat.mul_le_mul_left d hlog)
  calc
    (W.depth : ℝ) ≤ (2 * d : ℝ) * (Nat.log 2 p : ℝ) := by exact_mod_cast bound
    _ ≤ (2 * d : ℝ) * Real.logb 2 p :=
      mul_le_mul_of_nonneg_left (Real.natLog_two_le_logb p) (by positivity)

end Front
