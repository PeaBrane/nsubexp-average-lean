import Jet.Formula
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.MCSP.NP

/-! Bounded search for a circuit in exactly the basis used by `Easy`. -/

namespace Jet

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SuccinctVerifier
open Cslib.MCSP Cslib.Encoding
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Compute output depth directly on the raw code. Validity is checked separately. -/
def certDepth (n s : ℕ) (w : List Bool) : ℕ :=
  Circuit.rawDepthCode (σ := signature) n
    ((readCertificate n s w).1, [(readCertificate n s w).2])

private theorem valid_iff_decode (n s : ℕ) (w : List Bool) :
    validCertificate n s w = true ↔ (decodeCertificate n s w).isSome = true := by
  rw [isSome_decodeCertificate_iff]
  simp only [validCertificate, Bool.and_eq_true, decide_eq_true_eq]

private theorem decoded_depth_eval {n s : ℕ} {w : List Bool} {C : Circuit signature n 1}
    (h : decodeCertificate n s w = some C) :
    certDepth n s w = C.depth ∧
      ∀ z : Fin n → Bool, evalCertificate n s w (List.ofFn z) = C.eval interpretation z 0 := by
  have hc : C.code = ((readCertificate n s w).1, [(readCertificate n s w).2]) :=
    Circuit.code_of_ofCode_eq_some h
  have hout : (C.outputs 0).toNat = (readCertificate n s w).2 := by
    have := congrArg (fun p => p.2.headD 0) hc
    simpa [Circuit.code] using this
  constructor
  · rw [certDepth, ← hc, Circuit.rawDepthCode_code_eq_depth]
  · intro z
    rw [evalCertificate, Circuit.eval_eq_evalOutput, hout,
      show C.code.1 = (readCertificate n s w).1 by rw [hc]]

private theorem bounded_circuit {n d : ℕ} {f : (Fin n → Bool) → Bool} (h : Easy f d) :
    ∃ W : Circuit signature n 1, W.size ≤ 2 ^ d ∧ W.depth ≤ d ∧
      ∀ z, W.eval interpretation z 0 = f z := by
  obtain ⟨C, depth, eval⟩ := h
  have hd := (C.depth_toFormula_le 0).trans depth
  refine ⟨(C.toFormula 0).toCircuit, ?_, (Formula.depth_toCircuit_le _).trans hd, fun z ↦ ?_⟩
  · rw [Formula.size_toCircuit]
    have fan := Formula.fanInAtMost_of_arity_le Boolean.arity_le_two (C.toFormula 0)
    exact (Formula.size_lt_pow_depth fan le_rfl).le.trans (Nat.pow_le_pow_right two_pos hd)
  · rw [Formula.eval_toCircuit, Circuit.eval_toFormula, eval]

/-- The witnesses and the tests are fixed-width bit strings, even for an arbitrary function. -/
theorem easy_iff_certificate {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    Easy f d ↔ ∃ w : Fin (certLength n (2 ^ d)) → Bool,
      validCertificate n (2 ^ d) (List.ofFn w) = true ∧
      certDepth n (2 ^ d) (List.ofFn w) ≤ d ∧
      ∀ z : Fin n → Bool, evalCertificate n (2 ^ d) (List.ofFn w) (List.ofFn z) = f z := by
  constructor
  · intro h
    obtain ⟨W, hs, hd, he⟩ := bounded_circuit h
    let u := certificate n (2 ^ d) W.code.1 (W.outputs 0).toNat
    have hu : u.length = certLength n (2 ^ d) := length_certificate_code W hs
    obtain ⟨w, hw⟩ : ∃ w : Fin (certLength n (2 ^ d)) → Bool, List.ofFn w = u := by
      rw [← hu]
      exact ⟨u.get, List.ofFn_get u⟩
    have dec : decodeCertificate n (2 ^ d) u = some W := by
      simpa only [List.append_nil] using decodeCertificate_certificate_append W hs []
    obtain ⟨depth, value⟩ := decoded_depth_eval dec
    refine ⟨w, ?_⟩
    rw [hw, valid_iff_decode, dec, depth]
    exact ⟨rfl, hd, fun z => (value z).trans (he z)⟩
  · rintro ⟨w, valid, hd, he⟩
    have hw := (valid_iff_decode _ _ _).mp valid
    obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨depth, value⟩ := decoded_depth_eval hc
    rw [depth] at hd
    exact ⟨C, hd, fun z => (value z).symm.trans (he z)⟩

/-- The uniform single-input test. The gate budget is an explicit input to the parser. -/
def passesAt (n s d : ℕ) (w T z : List Bool) : Bool :=
  validCertificate n s w && decide (certDepth n s w ≤ d) &&
    (evalCertificate n s w z == tableValue T z)

theorem easy_iff_passes (n d : ℕ) (T : List Bool) :
    Easy (tableFunction n T) d ↔ ∃ w : Fin (certLength n (2 ^ d)) → Bool,
      ∀ z : Fin n → Bool, passesAt n (2 ^ d) d (List.ofFn w) T (List.ofFn z) = true := by
  rw [easy_iff_certificate]
  simp only [passesAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, tableFunction]
  constructor
  · rintro ⟨w, hv, hd, he⟩
    exact ⟨w, fun z => ⟨⟨hv, hd⟩, he z⟩⟩
  · rintro ⟨w, h⟩
    obtain ⟨⟨hv, hd⟩, _⟩ := h (fun _ => false)
    exact ⟨w, hv, hd, fun z => (h z).2⟩

private theorem certDepth_time {α : Type} {enc : α ↪ List Bool}
    {n s : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => certDepth (n a) (s a) (w a)) enc encUnary := by
  have hr := computableInPolyTime_readCertificate hn hs hw
  have hout := (cons encNat).comp (hr.snd'.prod (const ([] : List ℕ)))
  exact (Circuit.computableInPolyTime_rawDepthCode (σ := signature) Boolean.encOp).comp
    (hn.prod (hr.fst'.prod hout))

/-- Single-input verification takes polynomial time in the encoded tuple with unary bounds. -/
theorem passesAt_time :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List Bool × List Bool × List Bool =>
        passesAt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encBits (encProd encBits encBits))))) encBool := by
  have hn := fst encUnary (encProd encUnary (encProd encUnary
    (encProd encBits (encProd encBits encBits))))
  have rest := snd encUnary (encProd encUnary (encProd encUnary
    (encProd encBits (encProd encBits encBits))))
  have hs := rest.fst'
  have hd := rest.snd'.fst'
  have hw := rest.snd'.snd'.fst'
  have ht := rest.snd'.snd'.snd'.fst'
  have hz := rest.snd'.snd'.snd'.snd'
  exact bool_and' (bool_and' (computableInPolyTime_validCertificate hn hs hw)
    (unary_le' (certDepth_time hn hs hw) hd))
    ((computableInPolyTime_evalCertificate hn hs hw hz).beq
      (computableInPolyTime_tableValue.comp (ht.prod hz)))

end Jet
