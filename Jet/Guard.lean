import Jet.VerifierTypes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! Verifier guards compare the full powers and paired tags in binary. -/

namespace Jet.Chain

open Turing.MultiTapeTM ComputableInPolyTime

def header (K h t p : ℕ) : Bool :=
  decide (K ≤ h) && (decide (K ≤ t) && decide (2 ^ (h ^ 60) ≤ p))

def evenGuard (h t n : ℕ) : Bool :=
  decide (h < 2 ^ baseBits h t) && decide (n = evenLength (baseBits h t) h)

def oddGuard (c h t n : ℕ) (z : List Bool) (m len : ℕ) : Bool :=
  let b := sampleBits h t
  let B := codeBits c b
  let i := addr z
  decide (z.length = 3 * (b + 1)) && (decide (m < len) &&
    (decide (oddTag h i m < 2 ^ B) && decide (n = oddLength B h i m)))

@[simp] theorem header_iff {K h t p : ℕ} :
    header K h t p = true ↔ K ≤ h ∧ K ≤ t ∧ 2 ^ (h ^ 60) ≤ p := by
  simp only [header, Bool.and_eq_true, decide_eq_true_eq]

@[simp] theorem evenGuard_iff {h t n : ℕ} :
    evenGuard h t n = true ↔ h < 2 ^ baseBits h t ∧ n = evenLength (baseBits h t) h := by
  simp only [evenGuard, Bool.and_eq_true, decide_eq_true_eq]

@[simp] theorem oddGuard_iff {c h t n : ℕ} {z : List Bool} {m len : ℕ} :
    oddGuard c h t n z m len = true ↔
      z.length = 3 * (sampleBits h t + 1) ∧ m < len ∧
      oddTag h (addr z) m < 2 ^ codeBits c (sampleBits h t) ∧
      n = oddLength (codeBits c (sampleBits h t)) h (addr z) m := by
  simp only [oddGuard, Bool.and_eq_true, decide_eq_true_eq]

variable {α : Type} {enc : α ↪ List Bool} {h t p n m len : α → ℕ} {z : α → List Bool}

theorem poly_header (K : ℕ) (hh : ComputableInPolyTime h enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x ↦ header K (h x) (t x) (p x)) enc encBool := by
  have limit := binary_two_pow.comp ((unary_pow 60).comp hh)
  exact bool_and' (unary_le' (const K) hh)
    (bool_and' (unary_le' (const K) ht) (binary_le' limit (unary_to_binary.comp hp)))

theorem poly_evenGuard (hh : ComputableInPolyTime h enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ evenGuard (h x) (t x) (n x)) enc encBool := by
  have top := binary_two_pow.comp (poly_baseBits hh ht)
  have tag := unary_to_binary.comp hh
  have size := binary_mul' (const 2) (binary_add' top tag)
  exact bool_and' (binary_lt' tag top) ((unary_to_binary.comp hn).decide_eq' size)

theorem poly_oddGuard (c : ℕ) (hh : ComputableInPolyTime h enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hz : ComputableInPolyTime z enc encBits) (hm : ComputableInPolyTime m enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ oddGuard c (h x) (t x) (n x) (z x) (m x) (len x)) enc encBool := by
  have hb := poly_sampleBits hh ht
  have width := unary_mul' (const 3) (unary_add' hb (const 1))
  have top := binary_two_pow.comp (unary_mul' (const (100 * (c + 1))) hb)
  have tag := binary_pair' (unary_to_binary.comp hh)
    (binary_pair' (addr_time.comp hz) (unary_to_binary.comp hm))
  have size := binary_add' (binary_mul' (const 2) (binary_add' top tag)) (const 1)
  exact bool_and' ((length_bits_comp hz).decide_eq' width) (bool_and' (unary_lt' hm hlen)
    (bool_and' (binary_lt' tag top) ((unary_to_binary.comp hn).decide_eq' size)))

end Jet.Chain
