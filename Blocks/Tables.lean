import Blocks.Protocol
import Blocks.Delay

/-! Fixed depth multipliers suffice for this transfer, since the delayed padding
step is applied after obtaining hardness for an exponential time language. -/

namespace SumsOfProducts

open Filter Complexity

/-- The number of players in the communication test for a table of p address bits. -/
def players (p : ℕ) : ℕ := 2 ^ (Nat.log 2 p / 32)

/-- Every restriction by constants, with any fixed coordinates and any disjoint blocks.
Coordinates set to constants are retained as unused inputs. -/
def passesTest {p : ℕ} (f : BoolFun (Fin p)) : Prop :=
  ∀ (S : Set (Fin p)) [DecidablePred (· ∈ S)] (b : Fin p → 𝔽₂)
    (B : Fin (players p) → Set (Fin p)), DisjointBlocks B →
    HasProtocol (fun i ↦ foreheadView (B i)) (Nat.sqrt p)
      (fun x ↦ f (fun j ↦ if j ∈ S then b j else x j))

theorem shallow_passes (d : ℝ) : ∀ᶠ p : ℕ in atTop,
    ∀ f : BoolFun (Fin p), HasDepth f (d * Real.logb 2 p) → passesTest f := by
  filter_upwards [protocol_at_scale d] with p hp
  intro f low S inst b B disj
  have ht : blockCount p ≤ players p := by
    unfold blockCount players
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine hp f low _ ht B disj (fun x j ↦ if j ∈ S then b j else x j) ?_
  intro i x y agree j hj
  split
  · rfl
  · exact agree j hj

/-- For each depth coefficient there are arbitrarily late nonempty sets of tables
none of which have that depth bound. -/
theorem no_shallow_witness {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (W : ∀ h, Set (BoolFun (Fin (p h))))
    (resists : ¬ (∀ᶠ h in atTop, (W h).Nonempty → ∃ w ∈ W h, passesTest w))
    (d : ℝ) :
    ∃ᶠ h in atTop, (W h).Nonempty ∧
      ∀ w ∈ W h, ¬HasDepth w (d * Real.logb 2 (p h)) := by
  classical
  intro easy
  apply resists
  filter_upwards [easy, hp.eventually (shallow_passes d)] with h hh ht
  intro ne
  by_contra fail
  exact hh ⟨ne, fun w hw low ↦ fail ⟨w, hw, ht w low⟩⟩

/-- The hard-table test and the consequence of a circuit collapse are distinct
inputs. This is an implication only. -/
theorem nexp_from_tables {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (W : ∀ h, Set (BoolFun (Fin (p h))))
    (resists : ¬ (∀ᶠ h in atTop, (W h).Nonempty → ∃ w ∈ W h, passesTest w))
    (easy : NEXP ⊆ NC 1 → ∃ d : ℝ, ∀ᶠ h in atTop, (W h).Nonempty →
      ∃ w ∈ W h, HasDepth w (d * Real.logb 2 (p h))) :
    ∃ H ∈ NEXP, H ∉ NC 1 := by
  by_contra! all
  obtain ⟨d, hd⟩ := easy fun H hH ↦ all H hH
  apply no_shallow_witness hp W resists d
  filter_upwards [hd] with h hh
  rintro ⟨ne, high⟩
  obtain ⟨w, hw, low⟩ := hh ne
  exact high w hw low

/-- Conditional assembly. No premise here is postulated as an axiom. -/
theorem transfer {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (W : ∀ h, Set (BoolFun (Fin (p h))))
    (resists : ¬ (∀ᶠ h in atTop, (W h).Nonempty → ∃ w ∈ W h, passesTest w))
    (easy : NEXP ⊆ NC 1 → ∃ d : ℝ, ∀ᶠ h in atTop, (W h).Nonempty →
      ∃ w ∈ W h, HasDepth w (d * Real.logb 2 (p h)))
    (machines : ∀ H ∈ NEXP, ∃ M V a b, Delay.reports H M ∧
      Delay.verifier H (Delay.guard M) V a b) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ NC 1 := by
  obtain ⟨H, hH, hard⟩ := nexp_from_tables hp W resists easy
  obtain ⟨_, _, _, _, search, run⟩ := machines H hH
  exact Delay.delayed_padding hard search run

end SumsOfProducts
