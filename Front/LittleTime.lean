import Front.BitNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- The two decoders agree even on words with trailing zero bits. -/
theorem littleBits_eq_ofBits : littleBits = Turing.MultiTapeTM.ofBits := by
  have step : (fun (b : Bool) (n : ℕ) ↦ (if b then 1 else 0) + 2 * n) = Nat.bit := by
    funext b n
    rw [Nat.bit_val]
    cases b <;> simp <;> omega
  funext l
  rw [littleBits, Turing.MultiTapeTM.ofBits, step]

theorem littleBits_time : ComputableInPolyTime littleBits encBits encNat := by
  rw [littleBits_eq_ofBits]
  exact ComputableInPolyTime.bitsToNat

end Front
