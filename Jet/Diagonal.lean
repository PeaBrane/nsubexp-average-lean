import Jet.Boost
import Jet.Even
import Jet.Margin
import Jet.Seed
import Jet.EntryCheck

/-! The even branch. Amplification turns the worst-case table into an
average-case hard function on polynomially many active bits. -/
namespace Jet
open Cslib Cslib.Complexity.DepthPreservingBFNW.Internal Filter

noncomputable def amplified {k : ℕ} (e r : ℕ) (f : BooleanFunction k) :=
  padded r (bfnwHardFn k (2^e) f)

theorem even_low_correlation {k b e : ℕ} {f : BooleanFunction k}
    (hard : ¬ Easy f b) (room : e + 2 + reconCost k (2^e) ≤ b)
    (r : ℕ) (g : BooleanFunction (bfnwNg k (2^e) + r)) (easy : Easy g e) :
    correlation (binaryPredictor (amplified e r f)) (binaryPredictor g) ≤ 1 / (2 : ℝ)^e := by
  by_contra! gap
  obtain ⟨C,depth,agree⟩ := agreement_padded (f := bfnwHardFn k (2^e) f) easy gap
  obtain ⟨D,correct,low⟩ := even_recover (m := 2^e) (Nat.one_le_pow e 2 (by decide)) f C agree
  exact hard ⟨D, by omega, fun x => congrFun (correct x) 0⟩

private theorem exp_room {e : ℕ} (he : 30 ≤ e) : 3000000 * (e + 1) ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e _ ih => rw [pow_succ]; omega

theorem even_room {b e : ℕ} (hb : 30000000 ≤ b) (he : 1000000 * e ≤ b) :
    e + 2 + reconCost (3 * (b+1)) (2^e) ≤ b := by
  have size : 3 * (b+1) ≤ 2 ^ (b / 1000000) :=
    le_trans (by omega) (exp_room (by omega : 30 ≤ b / 1000000))
  have l := Nat.log_mono_right (b := 2) size
  rw [Nat.log_pow Nat.one_lt_two] at l
  have cost := recon_le (3 * (b+1)) (2^e)
  unfold logSize at cost
  rw [Nat.log_pow Nat.one_lt_two] at cost
  omega

open Cslib.MCSP Cslib.Complexity Turing.MultiTapeTM Cslib.Encoding Chain

/-- The same table supplies all padding lengths and every supported error exponent.
The entry checks are per-address tests with uniform challenges. -/
theorem hard_diagonal :
    ∃ (r : List Bool → PrenexCNF) (c : ℕ), 0 < c ∧
      ComputableInPolyTime r encBits encPrenexCNF ∧
      ComputableInPolyTime (fun x => gate (r x)) encBits encBool ∧
      ∀ᶠ b : ℕ in atTop, ∃ T : List Bool,
        let k := 3 * (b+1)
        T.length = 2^k ∧
        (∀ e, 1000000 * e ≤ b →
          bfnwNg k (2^e) ≤ (k+3)^20 * (e+11) ∧
          ∀ pad, ∀ g : BooleanFunction (bfnwNg k (2^e) + pad), Easy g e →
            correlation (binaryPredictor (amplified e pad (tableFunction k T)))
              (binaryPredictor g) ≤ 1 / (2 : ℝ)^e) ∧
        ∀ z : List Bool, z.length = k →
          let q := r (paddedAddress b z)
          let s := 2 ^ (c * b)
          (stages q).length + 1 ≤ s ∧
          ∀ (K : Type) [Field K] [CharP K 2] [Fintype K],
            8 * s ^ 2 ≤ Fintype.card K → EntryCheck q K s (tableValue T z) := by
  obtain ⟨r,c,pos,poly,gatePoly,good⟩ := hard_table_checks
  refine ⟨r,c,pos,poly,gatePoly,?_⟩
  filter_upwards [good, eventually_ge_atTop 30000000] with b hb large
  obtain ⟨T,len,hard,check⟩ := hb
  refine ⟨T,len,?_,check⟩
  intro e he
  refine ⟨?_,even_low_correlation hard (even_room large he)⟩
  simpa only [logSize, Nat.log_pow Nat.one_lt_two, Nat.add_assoc] using
    bfnwNg_le (3 * (b+1)) (2^e)

end Jet
