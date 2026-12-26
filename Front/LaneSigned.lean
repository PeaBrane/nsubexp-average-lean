import Front.SumHeader
import Front.ProductBatch

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def signedWord (b : ℕ) (s : SignedBit) : ℕ :=
  if s.1 then (if s.2 then 2 ^ b - 1 else 1) else 0

theorem signedWord_cast (b : ℕ) (s : SignedBit) :
    (signedWord b s : ZMod (2 ^ b)) = (signedInt s : ZMod (2 ^ b)) := by
  unfold signedWord signedInt
  split
  · split
    · rw [Nat.cast_sub (show 1 ≤ 2 ^ b from Nat.two_pow_pos b), ZMod.natCast_self,
        Nat.cast_one, zero_sub, Int.cast_neg, Int.cast_one]
    · rw [Nat.cast_one, Int.cast_one]
  · rw [Nat.cast_zero, Int.cast_zero]

def startWords (v : ProductInput) := v.2.map (signedWord (sumBits v.1))

open Turing.MultiTapeTM.ComputableInPolyTime in
private theorem signedWord_time :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × SignedBit ↦ signedWord (sumBits t.1) t.2)
      (encProd encHeader encPairBit) encNat := by
  have modulus := binary_two_pow.comp (sumBits_time.comp (fst encHeader encPairBit))
  have s := snd encHeader encPairBit
  unfold encPairBit at s
  exact ComputableInPolyTime.ite s.fst'
    (ComputableInPolyTime.ite s.snd' (binary_sub' modulus (const 1)) (const 1)) (const 0)

theorem startWords_time : ProductBatch encNat startWords := by
  have input : ProductBatch encPairBit Prod.snd := by
    refine ⟨products_fast, (Narrow.const prodWidth 4).mono fun v ↦ ?_⟩
    exact listMax_le fun s _ ↦ (signed_width s).le
  exact input.withHeader signedWord_time

theorem startWords_get (v : ProductInput) (i : ℕ) :
    ((startWords v).getD i 0 : ZMod (2 ^ sumBits v.1)) =
      (signedInt (v.2.getD i (false, false)) : ZMod (2 ^ sumBits v.1)) := by
  simp only [startWords, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v.2[i]? with
  | none => exact signedWord_cast (sumBits v.1) (false, false)
  | some s => exact signedWord_cast (sumBits v.1) s

end Front
