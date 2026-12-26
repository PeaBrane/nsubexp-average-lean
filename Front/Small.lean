import Shared.Complexity.Definitions.CircuitClasses
import SumsOfProducts.Formulas
import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence

/-! # From eventual binary formula depth to nonuniform NC¹ -/

noncomputable section

namespace Front

open Filter Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SemiCircuit
open scoped SumsOfProducts

private def fieldBit (b : Bool) : 𝔽₂ := if b then 1 else 0

private def readBit (a : 𝔽₂) : Bool := decide (a = 1)

private theorem read_field (b : Bool) : readBit (fieldBit b) = b := by
  cases b <;> simp [readBit, fieldBit]

private theorem field_read (a : 𝔽₂) : fieldBit (readBit a) = a := by
  rcases SumsOfProducts.bit_cases a with rfl | rfl <;> simp [readBit, fieldBit]

/-- Translate each two-input field operation to its Boolean truth table. -/
private theorem exists_b2_of_field {n : ℕ} (φ : SumsOfProducts.Formula (Fin n)) :
    ∃ F : Formula (fullSignature 2 Bool) n, F.depthWith binaryB2Cost ≤ φ.depth ∧
      ∀ x : Fin n → Bool,
        F.eval fullInterpretation x = readBit (φ.eval fun i ↦ fieldBit (x i)) := by
  induction φ with
  | var i =>
    exact ⟨.input i, le_rfl, fun x ↦ (read_field (x i)).symm⟩
  | const b =>
    let op : (fullSignature 2 Bool).Op := FullOp.con (readBit b)
    have ha : (fullSignature 2 Bool).Arity op = 0 := rfl
    refine ⟨.gate op (fun j ↦ Fin.elim0 (j.cast ha)), ?_, fun _ ↦ rfl⟩
    rw [Formula.depthWith_gate, show binaryB2Cost op = 0 from rfl, Nat.add_zero]
    exact Finset.sup_le fun j _ ↦ Fin.elim0 (j.cast ha)
  | gate op φ ψ ihφ ihψ =>
    obtain ⟨F, hF, eF⟩ := ihφ
    obtain ⟨G, hG, eG⟩ := ihψ
    let g (v : Fin 2 → Bool) := readBit (op (fieldBit (v 0)) (fieldBit (v 1)))
    let a : (fullSignature 2 Bool).Op := FullOp.fn g
    have ha : (fullSignature 2 Bool).Arity a = 2 := rfl
    refine ⟨Formula.gate₂ (σ := fullSignature 2 Bool) a ha F G, ?_, ?_⟩
    · exact (Formula.depthWith_gate₂ (op := a) (hop := ha) binaryB2Cost F G).trans_le
        (Nat.add_le_add (max_le_max hF hG) (binaryB2Cost_le_one a))
    · intro x
      refine (Formula.eval_gate₂ (op := a) (hop := ha) fullInterpretation F G x).trans ?_
      change readBit (op (fieldBit (F.eval fullInterpretation x))
        (fieldBit (G.eval fullInterpretation x))) = _
      simp only [eF, eG, field_read, SumsOfProducts.Formula.eval]

/-- Frontier's binary-gate depth for a De Morgan formula costs at most twice the field depth. -/
theorem formulaDepth_of_ofDepth {n D : ℕ} {f : (Fin n → Bool) → Bool}
    (h : (fun x : Fin n → 𝔽₂ ↦ if f (fun i ↦ decide (x i = 1)) then (1 : 𝔽₂) else 0)
      ∈ SumsOfProducts.ofDepth D) :
    formulaDepth f ≤ 2 * D := by
  obtain ⟨φ, hφ, eφ⟩ := h
  obtain ⟨F, hF, eF⟩ := exists_b2_of_field φ
  have computes : F.Computes fullInterpretation f := by
    intro x
    rw [eF, eφ]
    change readBit (fieldBit (f fun i ↦ readBit (fieldBit (x i)))) = f x
    simp only [read_field]
  exact (formulaDepth_le_two_mul_b2FormulaDepth f).trans
    (Nat.mul_le_mul_left 2 ((b2FormulaDepth_le computes).trans (hF.trans hφ)))

/-- A single depth coefficient covers the finitely many exceptional lengths, including zero. -/
theorem nc_one_of_eventually_ofDepth {L : Language Bool} {d : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, (fun x : Fin n → 𝔽₂ ↦
        if Complexity.atLength L n (fun i ↦ decide (x i = 1)) then (1 : 𝔽₂) else 0)
      ∈ SumsOfProducts.ofDepth (d * (Nat.log 2 n + 1))) :
    L ∈ Cslib.Circuits.Boolean.NC 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let M := (Finset.range N).sup fun n ↦ formulaDepth (L.slice n)
  refine mem_NC_one_iff_formulaDepth_le.mpr ⟨max (2 * d) M, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hd : formulaDepth (L.slice n) ≤ 2 * (d * (Nat.log 2 n + 1)) :=
      formulaDepth_of_ofDepth (f := Complexity.atLength L n) (hN n hn)
    rw [← Nat.mul_assoc] at hd
    exact hd.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hm : formulaDepth (L.slice n) ≤ M :=
      Finset.le_sup (f := fun i ↦ formulaDepth (L.slice i))
        (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact hm.trans ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

end Front
