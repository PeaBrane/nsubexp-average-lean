import SumsOfProducts.Formulas
import SumsOfProducts.Statements

/-! # Disjoint sums for the length slices of a nonuniform NC¹ language -/

noncomputable section

namespace SumsOfProducts

open Filter

private def encodeBit (b : Bool) : 𝔽₂ := if b then 1 else 0

private theorem decode_encodeBit (b : Bool) : decide (encodeBit b = 1) = b := by
  cases b <;> simp [encodeBit]

private theorem encodeBit_decode (a : 𝔽₂) : encodeBit (decide (a = 1)) = a := by
  rcases bit_cases a with rfl | rfl <;> simp [encodeBit]

variable {X : Type}

/-- Pad a gate of fan-in at most two with unused zero inputs. -/
private theorem binary_mem_ofDepth {k D : ℕ} (hk : k ≤ 2) (g : (Fin k → Bool) → Bool)
    (f : Fin k → (X → 𝔽₂) → Bool) (hf : ∀ i, (fun x ↦ encodeBit (f i x)) ∈ ofDepth D) :
    (fun x ↦ encodeBit (g fun i ↦ f i x)) ∈ ofDepth (D + 1) := by
  let F (i : ℕ) : BoolFun X :=
    if h : i < k then fun x ↦ encodeBit (f ⟨i, h⟩ x) else fun _ ↦ 0
  have hF (i : ℕ) : F i ∈ ofDepth D := by
    unfold F
    split
    · exact hf _
    · exact const_mem_ofDepth 0
  let op (a b : 𝔽₂) := encodeBit (g fun i ↦ decide ((if i.val = 0 then a else b) = 1))
  have eq : (fun x ↦ encodeBit (g fun i ↦ f i x)) = (fun x ↦ op (F 0 x) (F 1 x)) := by
    funext x
    unfold op
    apply congrArg encodeBit
    apply congrArg g
    funext i
    have h : (if i.val = 0 then F 0 x else F 1 x) = F i.val x := by
      by_cases hi : i.val = 0
      · rw [if_pos hi, hi]
      · rw [if_neg hi, show i.val = 1 by omega]
    rw [h]
    simp only [F, dif_pos i.isLt, decode_encodeBit]
  rw [eq]
  exact gate_mem_ofDepth op (hF 0) (hF 1)

private def readSource (C : Complexity.Circuit X Unit) (s : Complexity.Source X C.size)
    (x : X → 𝔽₂) : Bool :=
  match s with
  | .input i => decide (x i = 1)
  | .const b => b
  | .gate j => C.value (fun i ↦ x i = 1) j

private theorem readSource_gate (C : Complexity.Circuit X Unit) (j : Fin C.size)
    (x : X → 𝔽₂) :
    readSource C (.gate j) x = (C.gate j).fn (fun a ↦ readSource C (C.arg j a) x) := by
  change C.value (fun i ↦ x i = 1) j = _
  rw [Complexity.Circuit.value]
  apply congrArg (C.gate j).fn
  funext a
  cases C.arg j a <;> rfl

/-- Unfold the circuit below a wire, preserving the bound on the number of levels. -/
theorem ofDepth_of_binary_circuit {f : (X → Bool) → Bool} {s D : ℕ}
    (h : Complexity.InSizeDepth .binary f s D) :
    (fun x : X → 𝔽₂ ↦ encodeBit (f fun i ↦ x i = 1)) ∈ ofDepth D := by
  obtain ⟨C, gates, _, ⟨level, lower⟩, computes⟩ := h
  have wire (m : ℕ) (w : Complexity.Source X C.size)
      (below : ∀ j, w = .gate j → (level j).val < m) :
      (fun x ↦ encodeBit (readSource C w x)) ∈ ofDepth m := by
    induction m using Nat.strong_induction_on generalizing w with
    | _ m ih =>
      cases w with
      | input i =>
        simp only [readSource, encodeBit_decode]
        exact var_mem_ofDepth i
      | const b => exact const_mem_ofDepth (encodeBit b)
      | gate j =>
        have hj := below j rfl
        cases m with
        | zero => exact (Nat.not_lt_zero _ hj).elim
        | succ m =>
          simp only [readSource_gate]
          refine binary_mem_ofDepth (gates j) (C.gate j).fn (fun a ↦ readSource C (C.arg j a)) ?_
          intro a
          refine ih m (Nat.lt_succ_self _) (C.arg j a) ?_
          intro i hi
          exact lt_of_lt_of_le (show (level i).val < (level j).val from lower j a i hi)
            (Nat.le_of_lt_succ hj)
  have output (x : X → 𝔽₂) : readSource C (C.out ()) x = f (fun i ↦ x i = 1) := by
    have he : C.eval (fun i ↦ x i = 1) () = f (fun i ↦ x i = 1) := by rw [computes]
    rw [← he]
    unfold Complexity.Circuit.eval
    cases C.out () <;> rfl
  simpa only [output] using wire D (C.out ()) (fun j _ ↦ (level j).isLt)

variable (count : ℕ → ℕ)
    (upper : ∀ d : ℝ, ∀ᶠ n : ℕ in atTop, ∀ f : BoolFun (Fin n),
      HasDepth f (d * Real.logb 2 n) → ∀ B : Fin (count n) → Set (Fin n),
        DisjointBlocks B → IsDisjointSumOnBlocks B (((count n) ^ 2 : ℕ) : ℝ) f)

theorem shared_nc_one {L : Complexity.Lang} (hL : L ∈ Complexity.NC 1) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop,
      (fun x : Fin n → 𝔽₂ ↦ if Complexity.atLength L n (fun i ↦ x i = 1) then (1 : 𝔽₂) else 0)
        ∈ ofDepth (d * (Nat.log 2 n + 1)) := by
  obtain ⟨d, hd⟩ := hL
  refine ⟨d, ?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨f, hf, heq⟩ := ofDepth_of_binary_circuit hn
  rw [pow_one, Nat.log2_eq_log_two] at hf
  exact ⟨f, hf.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)), heq⟩

include upper

/-- One depth constant works eventually for all of the language's disjoint block families. -/
theorem nc1_has_short_disjoint_sums {L : Complexity.Lang} (hL : L ∈ Complexity.NC 1) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Fin (count n) → Set (Fin n), DisjointBlocks B →
      IsDisjointSumOnBlocks B (((count n) ^ 2 : ℕ) : ℝ)
        (fun x ↦ if Complexity.atLength L n (fun i ↦ x i = 1) then 1 else 0) := by
  obtain ⟨c, hc⟩ := hL
  filter_upwards [hc, upper c] with n hn hu
  refine hu _ (hasDepth_of_mem (ofDepth_of_binary_circuit hn) ?_)
  rw [pow_one, Nat.cast_mul, Nat.log2_eq_log_two]
  exact mul_le_mul_of_nonneg_left (Real.natLog_two_le_logb n) (Nat.cast_nonneg c)

/-- A single hard block family at each of arbitrarily large lengths excludes the language. -/
theorem not_mem_nc1_of_frequently_no_disjoint_sum (L : Complexity.Lang)
    (hard : ∃ᶠ n : ℕ in atTop, ∃ B : Fin (count n) → Set (Fin n), DisjointBlocks B ∧
      ¬ IsDisjointSumOnBlocks B (((count n) ^ 2 : ℕ) : ℝ)
        (fun x ↦ if Complexity.atLength L n (fun i ↦ x i = 1) then 1 else 0)) :
    L ∉ Complexity.NC 1 := by
  intro hL
  apply hard
  filter_upwards [nc1_has_short_disjoint_sums count upper hL] with n hn
  rintro ⟨B, hB, h⟩
  exact h (hn B hB)

end SumsOfProducts
