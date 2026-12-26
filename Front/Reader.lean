import Front.Exact
import Front.Fast

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev Input := List Bool × List Bool

def widthIn (u : Input) := u.1.length + Nat.size u.2.length
def volumeIn (u : Input) := u.2.length + certBits u.1.length

/-- An unpromised machine may budget the bit length of the second input.
Only certificates of the requested length are presented during the simulation. -/
theorem clock_on_guesses {T : Input → ℕ} (h : Bounded widthIn volumeIn T) :
    ∃ d : ℕ, ∀ x w : List Bool, w.length = certBits x.length →
      T (x, w) ≤ (w.length + 1) * (x.length + 2)^d := by
  obtain ⟨d, hd⟩ := h
  refine ⟨1 + 2 * d, fun x w len => (hd (x, w)).trans ?_⟩
  have bits : Nat.size w.length ≤ x.length + 1 := by
    apply Nat.size_le.mpr
    rw [len, certBits]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have wlen : widthIn (x, w) + 2 ≤ (x.length + 2)^2 := by
    change x.length + Nat.size w.length + 2 ≤ _
    nlinarith
  have m : volumeIn (x, w) + 1 ≤ (w.length + 1) * (x.length + 2) := by
    change w.length + certBits x.length + 1 ≤ _
    rw [← len]
    nlinarith
  rw [pow_add, pow_one, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul m (Nat.pow_le_pow_left wlen d)

abbrev Readable (f : Input → Bool) : Prop :=
  Fast widthIn volumeIn (encProd encBits encBits) encBool f

theorem Source.transfer_of_fast (S : Source)
    (read : ∀ s : Polynomial ℕ, ∃ f, Readable f ∧ ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length →
      ((∃ w : List Bool, w.length = certBits x.length ∧ f (x, w) = true) ↔ S.hasData s x)) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply S.transfer_of_readers
  intro s
  obtain ⟨f, ⟨T, M, hf, ht⟩, eq⟩ := read s
  exact ⟨⟨f, T, M, hf, clock_on_guesses ht⟩, eq⟩

end Front
