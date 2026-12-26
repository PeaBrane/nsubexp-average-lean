import Jet.Agreement
import Jet.PadCorrelation

/-! A predictor on a padded cube gives a circuit agreeing on the active bits.
The two extra gates allow a restriction and a choice of sign. -/

namespace Jet
open Cslib Cslib.Circuits Finset

def padded {n : ℕ} (r : ℕ) (f : BooleanFunction n) : BooleanFunction (n+r) :=
  fun x => f (fun i => x (Fin.castAdd r i))

theorem agreement_padded {n r d e : ℕ} {f : BooleanFunction n}
    {g : BooleanFunction (n+r)} (hg : Easy g d)
    (gap : 1 / (2 : ℝ)^e < correlation (binaryPredictor (padded r f)) (binaryPredictor g)) :
    ∃ C : Circuit Boolean.signature n 1, C.depth ≤ d + 2 ∧
      1/2 + (1/12 : ℝ) / ↑((2:ℕ)^e) ≤
        (#{x | C.eval Boolean.interpretation x 0 = f x} : ℝ) / 2^n := by
  obtain ⟨g',easy,better⟩ := pad_correlation (f := f) hg gap
  apply agreement_of_correlation (Nat.one_le_pow e 2 (by decide)) easy
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using better

end Jet
