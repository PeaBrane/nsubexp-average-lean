import Jet.Check
import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1

/-! Conjunctions and equality checks for the finite verifier. -/

namespace Jet.Chain

open Cslib Cslib.Circuits.Boolean

/-- A threshold at the full arity computes every finite conjunction, including the empty one. -/
theorem Checks.all {n a m : ℕ} {P : Fin m → BitString n → Prop} (hP : ∀ i, Checks (P i) a) :
    Checks (fun z ↦ ∀ i, P i z) (allCost m + a) := by
  unfold Checks at hP
  choose f low ok using hP
  have ht : Easy (threshold m m) (allCost m) := by
    refine ⟨thresholdDeMorganCircuit m m, ?_, fun x ↦
      congrFun (computes_thresholdDeMorganCircuit m m x) 0⟩
    have hl := Nat.clog_mono_right 2 (by omega : m + 1 ≤ m + 2)
    exact (depth_thresholdDeMorganCircuit_le m m).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 23 hl) 2)
  let x : BitString n → BitString m := fun z i ↦ f i z
  refine ⟨_, ht.subst x low, fun z ↦ ?_⟩
  change threshold m m (x z) = true ↔ ∀ i, P i z
  rw [threshold_self, decide_eq_true_iff]
  exact forall_congr' fun i ↦ ok i z

theorem Checks.and {n a : ℕ} {P Q : BitString n → Prop} (hP : Checks P a) (hQ : Checks Q a) :
    Checks (fun z ↦ P z ∧ Q z) (213 + a) := by
  obtain ⟨f, hf, pf⟩ := hP
  obtain ⟨g, hg, pg⟩ := hQ
  let x : BitString n → BitString 2 := fun z i ↦ if i = 0 then f z else g z
  have hx : ∀ i, Easy (fun z ↦ x z i) a := by
    intro i
    by_cases hi : i = 0
    · simpa only [x, if_pos hi] using hf
    · simpa only [x, if_neg hi] using hg
  let op : BooleanFunction 2 := fun b ↦ b 0 && b 1
  have ht : Easy op 213 := any_circuit op
  refine ⟨_, ht.subst x hx, fun z ↦ ?_⟩
  change (f z && g z) = true ↔ P z ∧ Q z
  rw [Bool.and_eq_true, pf z, pg z]

/-- Compare the two field encodings by a Boolean function of their concatenation. -/
theorem Bits.eq {n w a : ℕ} {hw : w ≠ 0} {f g : BitString n → BinaryField w}
    (hf : Bits hw f a) (hg : Bits hw g a) :
    Checks (fun z ↦ f z = g z) (bitsCost w + a) := by
  let x : BitString n → BitString (w + w) := fun z ↦
    Fin.append (BinaryField.equivBits hw (f z)) (BinaryField.equivBits hw (g z))
  have hx : ∀ i, Easy (fun z ↦ x z i) a := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [x, Fin.append_left] using hf i
    | right i => simpa only [x, Fin.append_right] using hg i
  let same : BooleanFunction (w + w) := fun b ↦
    decide (∀ i : Fin w, b (i.castAdd w) = b (Fin.natAdd w i))
  have ht : Easy same (69 * (w + w) + 75) := any_circuit same
  have hle : 69 * (w + w) + 75 ≤ bitsCost w := by unfold bitsCost; omega
  refine ⟨_, (ht.mono hle).subst x hx, fun z ↦ ?_⟩
  simp only [same, x, decide_eq_true_iff, Fin.append_left, Fin.append_right]
  exact ⟨fun h ↦ (BinaryField.equivBits hw).injective (funext h), fun h i ↦ by rw [h]⟩

end Jet.Chain
