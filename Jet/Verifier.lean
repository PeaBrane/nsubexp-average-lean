import Jet.Minimum
import Jet.Checks
import Jet.CheckEntries
import Jet.ExplicitTime

/-! The qualitative hard-witness family. All tables are explicit bit lists
and the deterministic running time is polynomial in the input pair, even
on malformed arguments. Correctness is asserted at the specified table length. -/

namespace Jet

open Filter Cslib MCSP Turing.MultiTapeTM ComputableInPolyTime

theorem check_iff (S : Front.Source) (x T : List Bool)
    (hT : T.length = 2 ^ width S x.length) :
    check S x T = true ↔ tableFunction (width S x.length) T ∈ tables S x := by
  rw [check, Bool.and_eq_true, entries_iff S x T hT (expected_pack S x T hT),
    testClauses_iff S x T hT]
  constructor
  · exact fun ⟨he, hw⟩ => ⟨_, hw, he.symm⟩
  · rintro ⟨w, hw, he⟩
    rw [assignment_pack S x T w he.symm]
    exact ⟨he.symm, hw⟩

/-- A single polynomial-time machine on unary parameter and explicit table.
The same infinite set works for all fixed logarithmic depth multipliers.
The quantifier over tables includes every accepting table on that length. -/
theorem explicit_minimum :
    ∃ (c : ℕ) (p : ℕ → ℕ) (V : ℕ × List Bool → Bool) (I : Set ℕ),
      (∀ h, p h = h + c * Nat.log 2 (h + 2)) ∧
      ComputableInPolyTime V (encProd encUnary encBits) encBool ∧
      I.Infinite ∧
      (∀ h ∈ I, ∃ T : List Bool, T.length = 2 ^ p h ∧ V (h,T) = true) ∧
      (∀ a : ℕ, ∀ᶠ h in atTop, h ∈ I → ∀ T : List Bool, T.length = 2 ^ p h →
        V (h,T) = true → ¬Easy (tableFunction (p h) T) (a * (Nat.log 2 h + 1))) := by
  obtain ⟨S, u, sel, I, hI, nonempty, hard⟩ := minimum_depth
  let p := fun h => width S (u h).length
  let V := fun a : ℕ × List Bool => check S (u a.1) a.2
  refine ⟨4 * S.c + 4, p, V, I, ?_, ?_, hI, ?_, ?_⟩
  · intro h
    unfold p
    rw [width_eq, sel.1 h]
  · exact (check_time S).comp ((sel.2.1.comp (fst encUnary encBits)).prod (snd encUnary encBits))
  · intro h hi
    obtain ⟨t, ht⟩ := nonempty h hi
    let T := List.ofFn (truthTable (p h) t)
    have len : T.length = 2 ^ p h := List.length_ofFn
    refine ⟨T, len, (check_iff S (u h) T len).mpr ?_⟩
    change tableFunction (p h) (List.ofFn (truthTable (p h) t)) ∈ tables S (u h)
    rw [tableFunction_ofFn_truthTable]
    exact ht
  · intro a
    filter_upwards [hard a] with h hh
    exact fun hi T len accept => hh hi _ ((check_iff S (u h) T len).mp accept)

end Jet
