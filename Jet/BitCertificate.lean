import Jet.DepthSearch
import Jet.LocalCertificate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
# A uniform checker and evaluator for single-output circuit certificates

The certificate carries the gate budget in unary. The checker can parse a malformed
certificate without ever generating an exponential budget from the depth parameter.
The evaluator recovers the arity from the supplied assignment.
-/

namespace Jet.Chain

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP
open Cslib.Circuits.Boolean.SuccinctVerifier
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace BitCertificate

def pack (s : ℕ) (w : List Bool) : List Bool := List.replicate s false ++ true :: w

def capacity (z : List Bool) : ℕ := z.findIdx (fun b ↦ b)

def payload (z : List Bool) : List Bool := z.drop (capacity z + 1)

theorem capacity_pack (s : ℕ) (w : List Bool) : capacity (pack s w) = s := by
  unfold capacity pack
  rw [List.findIdx_append, List.findIdx_eq_length_of_false (by simp)]
  simp [List.findIdx_cons]

theorem payload_pack (s : ℕ) (w : List Bool) : payload (pack s w) = w := by
  rw [payload, capacity_pack, pack, ← List.drop_drop, List.drop_left' (List.length_replicate ..),
    List.drop_one, List.tail_cons]

theorem capacity_time : ComputableInPolyTime capacity encBits encUnary :=
  findIdxWithInput (pred := fun _ b ↦ b) bitsToList (snd encBits encBool)

theorem payload_time : ComputableInPolyTime payload encBits encBits :=
  bitsDropWithInput ComputableInPolyTime.id' (unary_add' capacity_time (const 1))

def ok (p : (ℕ × ℕ) × List Bool) : Bool :=
  validCertificate p.1.1 (capacity p.2) (payload p.2) &&
    decide (certDepth p.1.1 (capacity p.2) (payload p.2) ≤ p.1.2)

def eval (p : List Bool × List Bool) : Bool :=
  evalCertificate p.2.length (capacity p.1) (payload p.1) p.2

theorem ok_time :
    ComputableInPolyTime ok (encProd (encProd encUnary encUnary) encBits) encBool := by
  have params := fst (encProd encUnary encUnary) encBits
  have z := snd (encProd encUnary encUnary) encBits
  have s := capacity_time.comp z
  have w := payload_time.comp z
  have raw := computableInPolyTime_readCertificate params.fst' s w
  have outs := (cons encNat).comp (raw.snd'.prod (const ([] : List ℕ)))
  have dep := (Circuit.computableInPolyTime_rawDepthCode (σ := signature) Boolean.encOp).comp
    (params.fst'.prod (raw.fst'.prod outs))
  exact bool_and' (computableInPolyTime_validCertificate params.fst' s w)
    (unary_le' dep params.snd')

theorem eval_time : ComputableInPolyTime eval (encProd encBits encBits) encBool := by
  have z := fst encBits encBits
  have y := snd encBits encBits
  exact computableInPolyTime_evalCertificate (length_bits_comp y) (capacity_time.comp z)
    (payload_time.comp z) y

private theorem easy_of_valid {n d s : ℕ} {w : List Bool}
    (hv : validCertificate n s w = true) (hd : certDepth n s w ≤ d) :
    Easy (fun x : BitString n ↦ evalCertificate n s w (List.ofFn x)) d := by
  have dec : (decodeCertificate n s w).isSome = true := by
    rw [isSome_decodeCertificate_iff]
    simpa only [validCertificate, Bool.and_eq_true, decide_eq_true_eq] using hv
  obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp dec
  have code : C.code = ((readCertificate n s w).1, [(readCertificate n s w).2]) :=
    Circuit.code_of_ofCode_eq_some hc
  rw [certDepth, ← code, Circuit.rawDepthCode_code_eq_depth] at hd
  refine ⟨C, hd, fun x ↦ ?_⟩
  have output : (C.outputs 0).toNat = (readCertificate n s w).2 := by
    simpa [Circuit.code] using congrArg (fun p ↦ p.2.headD 0) code
  change C.eval interpretation x 0 = evalCertificate n s w (List.ofFn x)
  rw [evalCertificate, Circuit.eval_eq_evalOutput, output, code]

theorem sound {n d : ℕ} {z : List Bool} (h : ok ((n, d), z) = true) :
    Easy (fun x : BitString n ↦ eval (z, List.ofFn x)) d := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [eval, List.length_ofFn]
  exact easy_of_valid h.1 h.2

private theorem pack_length (n s : ℕ) (w : BitString (certLength n s)) :
    (pack s (List.ofFn w)).length ≤ (n + s + 2) ^ 3 := by
  have expand : (n + s + 2) ^ 3 =
      s + (3 * (n + s + 1) ^ 2 + 1) + ((n + s) ^ 3 + 3 * (n + s) ^ 2 + 6 * n + 5 * s + 4) := by
    ring
  rw [pack, List.length_append, List.length_replicate, List.length_cons, List.length_ofFn, expand]
  exact (Nat.add_le_add_left (Nat.add_le_add_right (certLength_le_three_mul_sq n s) 1) s).trans
    (Nat.le_add_right _ _)

theorem complete {n d : ℕ} {f : BooleanFunction n} (h : Easy f d) :
    ∃ z : List Bool, ok ((n, d), z) = true ∧ z.length ≤ (n + 2 ^ d + 2) ^ 3 ∧
      ∀ x, eval (z, List.ofFn x) = f x := by
  obtain ⟨w, valid, depth, value⟩ := (easy_iff_certificate f d).mp h
  refine ⟨pack (2 ^ d) (List.ofFn w), ?_, pack_length n _ w, ?_⟩
  · simp only [ok, capacity_pack, payload_pack, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨valid, depth⟩
  · intro x
    simpa only [eval, List.length_ofFn, capacity_pack, payload_pack] using value x

end BitCertificate

/-- A fixed pair of polynomial-time machines works for all arities and depth bounds. -/
def bitCodec : CircuitCodec where
  ok := BitCertificate.ok
  eval := BitCertificate.eval
  okPoly := BitCertificate.ok_time
  evalPoly := BitCertificate.eval_time
  C := 3
  sound := BitCertificate.sound
  complete := BitCertificate.complete

end Jet.Chain
