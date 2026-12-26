import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Gather
import Mathlib.Tactic.Ring

/-! The list of answers, in query order, with a single overhead polynomial
in the width. All time and space are charged on the native multitape model. -/

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def passCost (len width d : ℕ) : ℕ := 2 * (len + 1) * (width + 1) ^ (d + 1)

private theorem lookup_budget (a n w d : ℕ) :
    (a + 1) * ((n + 1) * (w + 1) ^ d + 1) ≤ passCost n (a + w) d := by
  let W := a + w + 1
  have hp : 1 ≤ (n + 1) * W ^ d := by
    dsimp [W]
    exact Nat.succ_le_of_lt (by positivity)
  have hw : (n + 1) * (w + 1) ^ d ≤ (n + 1) * W ^ d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold W; omega) d)
  calc
    _ ≤ W * ((n + 1) * W ^ d + (n + 1) * W ^ d) :=
      Nat.mul_le_mul (by unfold W; omega) (Nat.add_le_add hw hp)
    _ = passCost n (a + w) d := by unfold W passCost; rw [pow_succ]; ring

theorem lookup_pass {α γ : Type} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (default : α) {b : γ → ℕ} {table : γ → List α} {queries : γ → List ℕ}
    {Tb Sb TT ST TQ SQ : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (htable : ComputableInOWithOutput table encIn (encList encα) TT ST)
    (hqueries : ComputableInOWithOutput queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMT : ∀ x, ∀ v ∈ table x, (encα v).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x)
    (ht : ∀ x, (table x).length ≤ 2 ^ b x)
    (hq : ∀ x, ∀ i ∈ queries x, i < 2 ^ b x) :
    let n := fun x => (table x).length + (queries x).length
    let w := fun x => (b x + (n x).size) + ((encNat (b x)).length + (n x).size + M x)
    ∃ d, ComputableInOWithOutput (fun x => (queries x).map fun i => (table x).getD i default)
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TT x + TQ x + passCost (n x) (w x) d)
      (fun x => (encIn x).length + Sb x + ST x + SQ x + passCost (n x) (w x) d) := by
  intro n w
  obtain ⟨d, comp⟩ := computableInO_gatherByIndex default hb htable hqueries hMT hMQ
  have eq := funext fun x => gatherByIndex_eq (b x) default (table x) (queries x) (ht x) (hq x)
  rw [eq] at comp
  refine ⟨d, comp.weaken (BigOLe.of_le fun x => ?_) (BigOLe.of_le fun x => ?_)⟩
  · exact Nat.add_le_add_left (lookup_budget _ _ _ _) _
  · apply Nat.add_le_add_left
    refine le_trans ?_ (lookup_budget (b x + (n x).size) (n x)
      ((encNat (b x)).length + (n x).size + M x) d)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Front
