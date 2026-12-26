import Jet.Chain

/-! Boolean evaluation of a scheduled prefix and its universal selector suffix. -/

namespace Jet.Chain

open Cslib.Logic.PL.ArithQBF

variable {V K : Type} [Field K] [DecidableEq V]

private theorem lin_boolean (f : Fn V K) (v : V) (σ : V → Bool) :
    applyStage (.lin, v) f (embed σ) = f (embed σ) := by
  cases h : σ v with
  | false =>
    have hv : embed (K := K) σ v = 0 := by simp [embed, h]
    simp only [applyStage, Operator.apply, hv, sub_zero, one_mul, zero_mul, add_zero]
    rw [← hv, Function.update_eq_self]
  | true =>
    have hv : embed (K := K) σ v = 1 := by simp [embed, h]
    simp only [applyStage, Operator.apply, hv, sub_self, zero_mul, one_mul, zero_add]
    rw [← hv, Function.update_eq_self]

private theorem lins_boolean (f : Fn V K) (xs : List V) (ops : List (Stage V))
    (σ : V → Bool) :
    run f (lins xs ++ ops) (embed σ) = run f ops (embed σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change applyStage (.lin, x) (run f (lins xs ++ ops)) (embed σ) = _
    rw [lin_boolean, ih]

private theorem embed_update (σ : V → Bool) (v : V) (b : Bool) :
    embed (K := K) (Function.update σ v b) =
      Function.update (embed σ) v (if b then 1 else 0) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp [embed]
  · simp [embed, Function.update_of_ne hi]

/-- Each inserted linearization pass preserves all Boolean values, including for repeated
coordinates and for an empty prefix. -/
theorem schedule_boolean {f : Fn V K} {g : (V → Bool) → Bool}
    (ok : ∀ σ, f (embed σ) = if g σ then 1 else 0)
    (xs : List V) (ops : List (Stage V)) (σ : V → Bool) :
    run f (schedule xs ops) (embed σ) = if bitRun g ops σ then 1 else 0 := by
  induction ops generalizing σ with
  | nil =>
    have h := lins_boolean f xs [] σ
    rw [List.append_nil] at h
    exact h.trans (ok σ)
  | cons op ops ih =>
    obtain ⟨o, v⟩ := op
    rw [schedule, lins_boolean, run]
    have h0 := embed_update (K := K) σ v false
    have h1 := embed_update (K := K) σ v true
    simp at h0 h1
    cases o
    case lin => exact (lin_boolean _ v σ).trans (ih σ)
    case ex | all =>
      simp only [applyStage, Operator.apply, ← h0, ← h1, ih, bitRun]
      rcases Bool.eq_false_or_eq_true (bitRun g ops (Function.update σ v false)) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (bitRun g ops (Function.update σ v true)) with hb | hb <;>
        simp [ha, hb]

/-- Universal updates reach all assignments agreeing off the list, even if a later
update overrides an earlier one. -/
private theorem all_updates (xs : List V) (g : (V → Bool) → Bool) (σ : V → Bool) :
    bitRun g (xs.map fun x => (.all, x)) σ = true ↔
      ∀ τ : V → Bool, (∀ v, v ∉ xs → τ v = σ v) → g τ = true := by
  induction xs generalizing σ with
  | nil =>
    constructor
    · intro h τ ht
      have eq : τ = σ := funext fun v => ht v (by simp)
      rw [eq]
      exact h
    · exact fun h => h σ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, bitRun, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ τ ht
      have keep : ∀ v, v ∉ xs → τ v = Function.update σ x (τ x) v := by
        intro v hv
        by_cases h : v = x
        · subst v
          simp
        · rw [Function.update_of_ne h]
          exact ht v (by simp [h, hv])
      cases h : τ x with
      | false =>
        rw [h] at keep
        exact h0 τ keep
      | true =>
        rw [h] at keep
        exact h1 τ keep
    · intro h
      have branch (b : Bool) (τ : V → Bool)
          (ht : ∀ v, v ∉ xs → τ v = Function.update σ x b v) : g τ = true := by
        apply h
        intro v hv
        rw [List.mem_cons, not_or] at hv
        rw [ht v hv.2, Function.update_of_ne hv.1]
      exact ⟨branch false, branch true⟩

/-- Quantifying a covering list of selectors leaves precisely the non-selector values fixed. -/
theorem selector_all {C : Type} [DecidableEq C] (cs : List C) (covers : ∀ c, c ∈ cs)
    (g : ((V ⊕ C) → Bool) → Bool) (σ : (V ⊕ C) → Bool) :
    bitRun g (cs.map fun c => (.all, Sum.inr c)) σ = true ↔
      ∀ τ : C → Bool, g (Sum.elim (fun v => σ (.inl v)) τ) = true := by
  have hm : (cs.map fun c => (.all, Sum.inr c) : List (Stage (V ⊕ C))) =
      (cs.map (Sum.inr : C → V ⊕ C)).map fun i => (.all, i) := by
    simp only [List.map_map, Function.comp_def]
  rw [hm, all_updates]
  constructor
  · intro h τ
    apply h
    rintro (v | c) hn
    · rfl
    · exact (hn (List.mem_map.mpr ⟨c, covers c, rfl⟩)).elim
  · intro h τ ht
    have eq : Sum.elim (fun v => σ (.inl v)) (fun c => τ (.inr c)) = τ := by
      funext i
      cases i with
      | inl v => exact (ht (.inl v) (by simp)).symm
      | inr c => rfl
    rw [← eq]
    exact h _

end Jet.Chain
