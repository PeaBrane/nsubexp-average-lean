import Jet.VerifierTypes
import Jet.PolyCheck

/-! # From a structured polynomial-time checker to a uniform bit-string verifier -/

namespace Jet.Chain

open Complexity Turing.MultiTapeTM

private def proofDecoder : Decoder encProofData :=
  Decoder.unary.pair (Decoder.bits.pair (Decoder.unary.pair
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits.list.list).list)))

private abbrev RawInput := List Bool × ℕ × ℕ × List Bool
private abbrev encRawInput := encProd encBits (encProd encUnary (encProd encUnary encBits))

private def rawCheck (V : Input → Bool) (p : RawInput) : Bool :=
  V (p.1, p.2.1, p.2.2.1, proofDecoder.decode p.2.2.2)

private theorem rawCheck_poly {V : Input → Bool} (poly : ComputableInPolyTime V encInput encBool) :
    ComputableInPolyTime (rawCheck V) encRawInput encBool := by
  have h : ComputableInPolyTime id encRawInput encRawInput := ComputableInPolyTime.id'
  have ha := proofDecoder.computableInPolyTime.comp h.snd'.snd'.snd'
  exact poly.comp (h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod ha)))

private theorem ptime_frame {ι : Type} {e : ι → Tree} {z : ι → List Bool} (hz : PTime e z) :
    PTime e (fun x ↦ (z x).flatMap (fun b ↦ [true, b]) ++ [false]) := by
  ptime

private theorem rawCheck_pdec {V : Input → Bool} (poly : ComputableInPolyTime V encInput encBool)
    {ι : Type} {e : ι → Tree} {word w : ι → List Bool} {h t : ι → ℕ}
    (hz : PTime e word) (hh : PTime e h) (ht : PTime e t) (hw : PTime e w) :
    PDec e (fun x ↦ V (word x, h x, t x, proofDecoder.decode (w x)) = true) := by
  exact pdec_of_boolean (x := fun x ↦ (word x, h x, t x, w x)) (rawCheck_poly poly)
    ((ptime_frame hz).append ((ptime_frame (hh.replicate (.const true))).append
      ((ptime_frame (ht.replicate (.const true))).append hw)))

-- A split point represents h in unary. Soundness for all structured proofs allows
-- any split, including on malformed words. The schedule is recomputed at each split.
private def splitCheck (t : ℕ → ℕ) (V : Input → Bool) (p : List Bool × List Bool) : Prop :=
  ∃ h < p.2.length + 1, V (p.1, h, t h, proofDecoder.decode (p.2.drop h)) = true

private theorem splitCheck_pdec {t : ℕ → ℕ} {V : Input → Bool} (time : PTime enc t)
    (poly : ComputableInPolyTime V encInput encBool) : PDec enc (splitCheck t V) := by
  have input : PTime (enc : List Bool × List Bool → Tree) (fun x ↦ x) := .self
  refine PDec.bexLT (p := fun (p : List Bool × List Bool) h ↦
    V (p.1, h, t h, proofDecoder.decode (p.2.drop h)) = true) input.snd.length.succ ?_
  have hi : PTime (ext (enc : List Bool × List Bool → Tree) fun _ ↦ ℕ) (fun p ↦ p.2) := .var
  have ht : PTime (ext (enc : List Bool × List Bool → Tree) fun _ ↦ ℕ) (fun p ↦ t p.2) :=
    time.pull (e' := ext (enc : List Bool × List Bool → Tree) fun _ ↦ ℕ)
      (fun p : (Σ _ : List Bool × List Bool, ℕ) ↦ p.2) hi
  exact rawCheck_pdec poly input.fst.weaken hi ht (hi.drop input.snd.weaken)

private theorem split_length {h n : ℕ} (hh : 100 ≤ h) (hn : n ≤ 2 ^ (h ^ 61)) :
    h + n ≤ 2 ^ (h ^ 62) := by
  have h₁ : h ≤ h ^ 61 := Nat.le_self_pow (by decide) _
  have h₂ : h ≤ 2 ^ (h ^ 61) := h₁.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have h₃ : h ^ 61 + 1 ≤ h ^ 62 :=
    Nat.pow_lt_pow_right (show 1 < h by omega) (show 61 < 62 by decide)
  calc
    _ ≤ 2 ^ (h ^ 61) + 2 ^ (h ^ 61) := Nat.add_le_add h₂ hn
    _ = 2 ^ (h ^ 61 + 1) := by rw [pow_succ 2 (h ^ 61), Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h₃

/-- A total polynomial-time checker may use structured proof data and a recomputed schedule.
Only one accepting proof per word needs to meet the length bound. -/
theorem verified_input {t : ℕ → ℕ} {L : Complexity.Lang} {V : Input → Bool}
    (time : PTime enc t) (poly : ComputableInPolyTime V encInput encBool)
    (sound : ∀ word h a, V (word, h, t h, a) = true → word ∈ L)
    (complete : ∀ word ∈ L, ∃ h, 100 ≤ h ∧ Jet.fitsLength t word.length h ∧
      ∃ a, (encProofData a).length ≤ 2 ^ (h ^ 61) ∧ V (word, h, t h, a) = true) :
    Jet.UniformVerifier t L := by
  have valid : ∀ word ∈ recognized (splitCheck t V), word ∈ L := by
    rintro word ⟨w, h, _, ok⟩
    exact sound word h _ ok
  have small : ∀ word ∈ L, ∃ h, fitsLength t word.length h ∧
      ∃ w : List Bool, w.length ≤ 2 ^ (h ^ 62) ∧ splitCheck t V (word, w) := by
    intro word hw
    obtain ⟨h, hh, fits, a, ha, ok⟩ := complete word hw
    refine ⟨h, fits, List.replicate h false ++ encProofData a, ?_, h, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]
      exact split_length hh ha
    · simp only [List.length_append, List.length_replicate]
      omega
    · change V (word, h, t h,
        proofDecoder.decode ((List.replicate h false ++ encProofData a).drop h)) = true
      rw [List.drop_left' (List.length_replicate ..), proofDecoder.decode_enc]
      exact ok
  have eq : recognized (splitCheck t V) = L := by
    apply Set.ext
    intro word
    refine ⟨valid word, fun hw ↦ ?_⟩
    obtain ⟨_, _, w, _, ok⟩ := small word hw
    exact ⟨w, ok⟩
  rw [← eq]
  exact verifier_of_certificates (splitCheck_pdec time poly)
    ⟨62, fun word hw ↦ small word (valid word hw)⟩

end Jet.Chain
