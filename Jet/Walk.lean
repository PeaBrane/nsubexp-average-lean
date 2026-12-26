import Jet.Check
import Jet.Suffix
import Jet.BitAll
import Jet.BitOps

/-! Parallel suffix tests for transitions that preserve depth-one coordinates. -/
namespace Jet.Chain

open Cslib Cslib.Circuits

private theorem letter_bits {m w : ℕ} (hw : w ≠ 0) (i : Fin m) :
    Bits hw (fun z : BitString (m * w) ↦
      (BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm z i) 1 := by
  intro j
  refine ⟨Circuit.wiring Boolean.signature (fun _ ↦ finProdFinEquiv (i, j)),
    by simp [Circuit.depth_wiring], ?_⟩
  intro z
  let bits := (BinaryField.equivBits hw).toEquiv
  change BitString.block z i j = bits (bits.symm (BitString.block z i)) j
  exact (congrFun (bits.apply_symm_apply (BitString.block z i)) j).symm

theorem walk_checks {V : Type} {w m d : ℕ} (hw : w ≠ 0)
    (test : SuffixTest (BinaryField w) (Point V (BinaryField w)))
    (x₀ : Point V (BinaryField w))
    (simple : ∀ j < m, ∀ (x : BitString (m * w) → Point V (BinaryField w))
        (y : BitString (m * w) → BinaryField w),
      (∀ i, Bits hw (fun z ↦ x z i) 1) → Bits hw y 1 →
      ∀ i, Bits hw (fun z ↦ test.step j (x z) (y z) i) 1)
    (pass : ∀ j < m, ∀ (x : BitString (m * w) → Point V (BinaryField w))
        (y : BitString (m * w) → BinaryField w),
      (∀ i, Bits hw (fun z ↦ x z i) 1) → Bits hw y 1 →
      Checks (fun z ↦ test.passes j (x z) (y z)) d)
    (last : ∀ x : BitString (m * w) → Point V (BinaryField w),
      (∀ i, Bits hw (fun z ↦ x z i) 1) → Checks (fun z ↦ test.terminal (x z)) d) :
    Checks (fun z ↦ test.accepts m x₀
      ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm z)) (allCost (m + 1) + d) := by
  -- Keep the original input arity while peeling off letters from the suffix.
  have family (k : ℕ) : k ≤ m → ∀ (x : BitString (m * w) → Point V (BinaryField w))
      (u : BitString (m * w) → Fin k → BinaryField w),
      (∀ i, Bits hw (fun z ↦ x z i) 1) → (∀ i, Bits hw (fun z ↦ u z i) 1) →
      ∃ P : Fin (k + 1) → BitString (m * w) → Prop, (∀ i, Checks (P i) d) ∧
        ∀ z, (∀ i, P i z) ↔ test.accepts k (x z) (u z) := by
    induction k with
    | zero =>
      intro _ x u hx _
      refine ⟨fun _ z ↦ test.terminal (x z), fun _ ↦ last x hx, ?_⟩
      exact fun _ ↦ ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    | succ j ih =>
      intro hk x u hx hu
      have hj : j < m := hk
      let y := fun z ↦ u z 0
      let state := fun z ↦ test.step j (x z) (y z)
      obtain ⟨P, hP, ok⟩ := ih hj.le state (fun z ↦ Fin.tail (u z))
        (simple j hj x y hx (hu 0)) (fun i ↦ hu i.succ)
      refine ⟨Fin.cons (α := fun _ ↦ BitString (m * w) → Prop)
        (fun z ↦ test.passes j (x z) (y z)) P, ?_, ?_⟩
      · rw [Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact ⟨pass j hj x y hx (hu 0), hP⟩
      · intro z
        rw [Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact and_congr Iff.rfl (ok z)
  obtain ⟨P, hP, ok⟩ := family m le_rfl (fun _ ↦ x₀)
    (BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
    (fun i ↦ Bits.constant hw (m * w) (x₀ i)) (letter_bits hw)
  obtain ⟨f, low, correct⟩ := Checks.all hP
  exact ⟨f, low, fun z ↦ (correct z).trans (ok z)⟩

end Jet.Chain
