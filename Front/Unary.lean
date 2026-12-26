import Front.Clock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-! Construction of the unary certificate length with polynomial overhead per output bit. -/

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime in
private theorem cert_exponent :
    ComputableInPolyTime (fun x : List Bool ↦ x.length - Nat.size (x.length + 1) ^ 2)
      encBits encUnary := by
  have h : ComputableInPolyTime (fun x : List Bool ↦ x.length + 1) encBits encUnary :=
    unary_add' length_bits (ComputableInPolyTime.const 1)
  exact unary_sub' length_bits ((unary_pow 2).comp (binary_size.comp (unary_to_binary.comp h)))

private theorem cert_cost {n t z c d : ℕ} (h : t + z ≤ c * (n + 1) ^ d) :
    t + z * certBits n ≤ c * (certBits n * (n + 2) ^ d + 1) := by
  have hp : 0 < certBits n := Nat.one_le_two_pow
  calc
    _ ≤ t * certBits n + z * certBits n :=
      Nat.add_le_add (Nat.le_mul_of_pos_right t hp) le_rfl
    _ = (t + z) * certBits n := (add_mul _ _ _).symm
    _ ≤ (c * (n + 2) ^ d) * certBits n := Nat.mul_le_mul_right _
      (h.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ _) d)))
    _ = c * (certBits n * (n + 2) ^ d) := by rw [Nat.mul_assoc, Nat.mul_comm _ (certBits n)]
    _ ≤ _ := Nat.mul_le_mul_left c (Nat.le_succ _)

/-- Unary construction charges the actual certificate length in both time and space. -/
theorem cert_length :
    ∃ d : ℕ, ComputableInOWithOutput (fun x : List Bool ↦ certBits x.length) encBits encUnary
      (fun x ↦ certBits x.length * (x.length + 2) ^ d)
      (fun x ↦ certBits x.length * (x.length + 2) ^ d) := by
  obtain ⟨T, S, hT, hS, hexp⟩ := cert_exponent.exists_computableInO
  simp only [Turing.MultiTapeTM.encBits_apply] at hT hS
  have hpoly : PolyBounded (fun x : List Bool ↦ x.length)
      (fun x ↦ T x + S x + (x.length + 1)) :=
    (hT.add hS).add (PolyBounded.self.add (.const 1))
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  refine ⟨d, ((ComputableInOWithOutput.unary_two_pow.comp hexp).mono c
    (fun x ↦ ?_) (fun x ↦ ?_)).of_enc_eq fun _ ↦ rfl⟩
  · have h := hcd x
    exact cert_cost (n := x.length) (t := T x) (z := x.length - Nat.size (x.length + 1) ^ 2 + 1)
      (c := c) (d := d) (by omega)
  · have h := hcd x
    simpa only [one_mul, certBits] using
      cert_cost (n := x.length) (t := S x) (z := 1) (c := c) (d := d) (by omega)

end Front
