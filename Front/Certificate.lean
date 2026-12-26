import Front.Unary
import Front.Envelope
import Front.Address
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier

/-! From a fixed, bounded deterministic verifier to the binary diagonal argument.
The certificate length is constructed by the compiled machine. -/
namespace Front

open Cslib Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM Filter

structure ShortVerifier where
  accept : List Bool × List Bool → Bool
  time : List Bool × List Bool → ℕ
  space : List Bool × List Bool → ℕ
  runs : ComputableInOWithOutput accept (encProd encBits encBits) encBool time space
  clock : ∃ d : ℕ, ∀ x w : List Bool, w.length = certBits x.length →
    time (x, w) ≤ (w.length + 1) * (x.length + 2)^d

namespace ShortVerifier
variable (V : ShortVerifier)

def language : Set (List Bool) :=
  {x | ∃ w : List Bool, w.length = certBits x.length ∧ V.accept (x, w) = true}

/-- A single language works for every polynomial loss in the time hierarchy. -/
theorem small (e : ℕ) :
    V.language ∈ NTIME encBits (fun n => 2 ^ n / (n+1) ^ (e+1)) := by
  obtain ⟨c, hc⟩ := cert_length
  obtain ⟨d, hd⟩ := V.clock
  obtain ⟨M, hM⟩ := eventually_atTop.mp (saving (max c (max d 1)) e)
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := M) (C₀ := 4) hc V.runs ?_
  intro x w large len
  simp only [Turing.MultiTapeTM.encBits_apply] at large ⊢
  have le (k : ℕ) (hk : k ≤ max c (max d 1)) :
      certBits x.length * (x.length + 2) ^ k ≤ 2 ^ x.length / (x.length + 1) ^ (e+1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)).trans (hM _ large)
  have hpos : 0 < certBits x.length := by unfold certBits; positivity
  have read := le 1 (by omega)
  rw [pow_one] at read
  have input := (Nat.le_mul_of_pos_left (x.length + 2) hpos).trans read
  have make := le c (by omega)
  have run := hd x w len
  have use := run.trans (Nat.mul_le_mul_right _ (show w.length + 1 ≤
    2 * certBits x.length by omega))
  rw [Nat.mul_assoc] at use
  have work := use.trans (Nat.mul_le_mul_left 2 (le d (by omega)))
  omega

end ShortVerifier

namespace Source

/-- The short verifier is required to be sound only at large lengths and
complete only on witnesses satisfying the chosen structural test. -/
theorem covered_of_verifier (S : Source) {test : ∀ x, BooleanFunction (S.r x) → Prop}
    (V : ShortVerifier) (N : ℕ)
    (sound : ∀ x : List Bool, N ≤ x.length → ∀ w : List Bool, w.length = certBits x.length →
      V.accept (x, w) = true → x ∈ S.H)
    (complete : ∀ x : List Bool, N ≤ x.length → ∀ f, S.accepts x f → test x f →
      ∃ w : List Bool, w.length = certBits x.length ∧ V.accept (x, w) = true) :
    S.Covered test := by
  refine ⟨V.language, V.small S.e, N, fun x large => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, yes⟩
    exact sound x large w hw yes
  · rintro ⟨f, hf, pass⟩
    exact complete x large f hf pass

end Source
end Front
