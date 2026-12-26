/-
The simulation and interval contradiction are adapted from CSLib Frontier's
LazyDiagonal and FineNondeterministicExponentialTime.
Copyright (c) 2026 Samuel Schlesinger. Released under the Apache 2.0 license.
-/
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Exponential
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog

/-! A polynomial-time choice of one input at each length for the fine exponential
hierarchy. Each machine description gets arbitrarily late, uninterrupted intervals
of the pinned diagonal. No new universal simulator is needed. -/

namespace Jet.Unary

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.Diagonal
open Cslib.Complexity.FineExpLazyDiagonal
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

private abbrev State := ℕ × ℕ × ℕ
private abbrev encState := encProd encUnary (encProd encUnary encUnary)

/-- The state records current length, stage start and stage number. -/
private def step (c : ℕ) (s : State) : State :=
  if Nat.size (s.1 + 1) ≤ horizon c (2 * s.2.1 + 1) then
    (s.1 + 1, s.2)
  else
    (s.1 + 1, s.1 + 1, s.2.2 + 1)

private def state (c n : ℕ) : State := (step c)^[n] (0, 0, 0)

private theorem state_succ (c n : ℕ) : state c (n + 1) = step c (state c n) :=
  Function.iterate_succ_apply' ..

private theorem state_bound (c n : ℕ) :
    (state c n).1 = n ∧ (state c n).2.1 ≤ n ∧ (state c n).2.2 ≤ n := by
  induction n with
  | zero => exact ⟨rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    rw [state_succ, step]
    split <;> simp [ih.1, ih.2.2, Nat.le_succ_of_le ih.2.1, Nat.le_succ_of_le ih.2.2]

open Turing.MultiTapeTM.ComputableInPolyTime in
private theorem step_time (c : ℕ) : ComputableInPolyTime (step c) encState encState := by
  have hn := unary_add' (fst encUnary (encProd encUnary encUnary)) (const 1)
  have hs := snd encUnary (encProd encUnary encUnary)
  have ha := hs.fst'
  have hi := hs.snd'
  have hd := binary_size.comp (unary_to_binary.comp hn)
  have hd' := binary_size.comp (unary_to_binary.comp (unary_sub' hd (const 1)))
  have hr := unary_add' (unary_add' (unary_mul' (const 2) ha) (const 1)) (const c)
  have h := (unary_le.comp (hd'.prod hr)).ite (hn.prod hs)
    (hn.prod (hn.prod (unary_add' hi (const 1))))
  refine h.of_enc_eq fun s => ?_
  have heq : Nat.size (s.1 + 1) ≤ horizon c (2 * s.2.1 + 1) ↔
      Nat.size (Nat.size (s.1 + 1) - 1) ≤ 2 * s.2.1 + 1 + c := by
    conv_rhs => rw [Nat.size_le]
    unfold horizon
    have := Nat.two_pow_pos (2 * s.2.1 + 1 + c)
    omega
  simp only [step, heq, Function.comp_apply, decide_eq_true_eq]

private theorem state_time (c : ℕ) : ComputableInPolyTime (state c) encUnary encState := by
  refine ComputableInPolyTime.iterate (count := id) (init := fun _ => (0, 0, 0))
    ComputableInPolyTime.id' (ComputableInPolyTime.const _) (step_time c)
    (bound := fun n => 5 * (n + 1)) ?_ ?_
  · exact PolyBounded.of_forall_le 5 1 fun n => by simp [encUnary_apply]
  · intro n i hi
    change i ≤ n at hi
    change (encState (state c i)).length ≤ _
    have := state_bound c i
    simp only [encState, length_encProd, encUnary_apply, List.length_replicate]
    omega

private def padded (a i : ℕ) : List Bool :=
  i.bits ++ List.replicate (a - i.bits.length) false

private def frame (w : List Bool) (n : ℕ) : List Bool :=
  (delimit w ++ List.replicate (n - (2 * w.length + 1)) false).take n

/-- The unique selected word of length n. -/
def input (c n : ℕ) : List Bool :=
  frame (padded (state c n).2.1 (state c n).2.2) n

@[simp] theorem length_input (c n : ℕ) : (input c n).length = n := by
  simp only [input, frame, List.length_take, List.length_append, length_delimit,
    List.length_replicate]
  omega

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem input_time (c : ℕ) : ComputableInPolyTime (input c) encUnary encBits := by
  have hs := (snd encUnary (encProd encUnary encUnary)).comp (state_time c)
  have hb := natBits.comp (unary_to_binary.comp hs.snd')
  have hw := bitsAppend hb
    ((bitsReplicate false).comp (unary_sub' hs.fst' (length_bits_comp hb)))
  have hl := unary_add' (unary_mul' (const 2) (length_bits_comp hw)) (const 1)
  have hn : ComputableInPolyTime id encUnary encUnary := id'
  exact bitsTakeWithInput (bitsAppend (ComputableInPolyTime.delimit.comp hw)
    ((bitsReplicate false).comp (unary_sub' hn hl))) hn

private def cutoff (c a : ℕ) := 2 ^ horizon c (2 * a + 1)

private theorem cutoff_gt (c a : ℕ) : 2 * a + 1 < cutoff c a := by
  have h₁ : 2 * a + 1 < 2 ^ (2 * a + 1 + c) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  exact h₁.trans Nat.lt_two_pow_self

private theorem in_stage (c a i : ℕ) (ha : state c a = (a, a, i))
    (n : ℕ) (hn : a ≤ n) (hu : n < cutoff c a) : state c n = (n, a, i) := by
  induction n, hn using Nat.le_induction with
  | base => exact ha
  | succ n hn ih =>
    have ht : Nat.size (n + 1) ≤ horizon c (2 * a + 1) := Nat.size_le.mpr hu
    rw [state_succ, ih (by omega)]
    simp only [step, ht, ↓reduceIte]

private theorem stage (c i : ℕ) : ∃ a, i ≤ a ∧ state c a = (a, a, i) := by
  induction i with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ i ih =>
    obtain ⟨a, hia, ha⟩ := ih
    have hcut := cutoff_gt c a
    set k := cutoff c a - 1 with hkdef
    have hk : k + 1 = cutoff c a := by omega
    have hstate := in_stage c a i ha k (by omega) (by omega)
    have ht : ¬Nat.size (k + 1) ≤ horizon c (2 * a + 1) := by
      rw [Nat.size_le, hk]
      exact lt_irrefl _
    refine ⟨k + 1, by omega, ?_⟩
    rw [state_succ, hstate]
    simp only [step, ht, ↓reduceIte]

/-- A full lazy-diagonal interval, at arbitrarily late lengths, for every code. -/
private theorem interval (c : ℕ) (code : List Bool) (M : ℕ) :
    ∃ w : List Bool, M ≤ 2 * w.length + 1 ∧ shortDesc w = true ∧ undelimit w = code ∧
      ∀ n, 2 * w.length + 1 ≤ n → n < 2 ^ horizon c (2 * w.length + 1) →
        input c n = delimit w ++ List.replicate (n - (2 * w.length + 1)) false := by
  let z := delimit code ++ List.replicate (M + 2 ^ code.length) false
  let i := z.foldr Nat.bit 1
  obtain ⟨a, ha, hstart⟩ := stage c i
  have hb : i.bits = z ++ [true] := Nat.bits_foldr_bit_one z
  have hl : i.bits.length ≤ a := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_self _).trans ha
  have hlow : M + 2 ^ code.length ≤ a := by
    rw [hb] at hl
    simp only [z, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hl
    omega
  set w := padded a i
  have hw : w.length = a := by
    simp only [w, padded, List.length_append, List.length_replicate]
    omega
  have hc : undelimit w = code := by
    simp only [w, padded, hb, z, List.append_assoc, undelimit_delimit_append]
  have hMa : M ≤ a := (Nat.le_add_right _ _).trans hlow
  refine ⟨w, hMa.trans (by omega), ?_, hc, ?_⟩
  · rw [shortDesc, decide_eq_true_eq, hc, hw]
    exact (Nat.le_add_left _ _).trans hlow
  · intro n hn hu
    rw [hw] at hn hu
    have hst := in_stage c a i hstart n (by omega) hu
    change frame (padded (state c n).2.1 (state c n).2.2) n = _
    rw [hst]
    change frame w n = _
    rw [frame]
    apply List.take_of_length_le
    rw [List.length_append, length_delimit, List.length_replicate, hw]
    omega

/-- The unary language whose accepting computations will supply the tables. -/
def language (e c : ℕ) : Set ℕ := input c ⁻¹' fineExpLazyDiagonal e c

/-- Use the binary power and the geometric binary-to-unary conversion. The
ordinary unary iteration bound would charge an extra factor of n. -/
theorem mem_of_fine {e c : ℕ}
    (h : fineExpLazyDiagonal e c ∈ NTIME encBits fun n => 2 ^ n) :
    language e c ∈ NTIME encUnary fun n => 2 ^ n := by
  obtain ⟨V, d, hV, hv⟩ := exists_verifier_of_mem_NTIME h
  have hclock : ComputableInPolyTime (fun n : ℕ => 2 ^ (n + (d + 1))) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
        (ComputableInPolyTime.const (d + 1)))
  obtain ⟨T, S, hT, _, hclk⟩ := hclock.exists_computableInO
  obtain ⟨A, hA⟩ := hT.exists_le_mul_two_pow
  obtain ⟨U, R, hU, _, hu⟩ := (input_time c).exists_computableInO
  obtain ⟨B, hB⟩ := hU.exists_le_mul_two_pow
  have hℓ := ComputableInOWithOutput.natToUnary.comp hclk
  have hpair := (hu.comp (ComputableInOWithOutput.fst encUnary encBits)).prod
    (ComputableInOWithOutput.snd encUnary encBits)
  have hset : language e c =
      {n : ℕ | ∃ v : List Bool, v.length = 2 ^ (n + (d + 1)) ∧ V (input c n, v) = true} := by
    refine Set.ext fun n => hv (input c n) (2 ^ (n + (d + 1))) ?_
    simp only [MultiTapeTM.encBits_apply, length_input]
    have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    calc d * 2 ^ n + d
        ≤ 2 ^ d * 2 ^ n + 2 ^ d * 2 ^ n := Nat.add_le_add (Nat.mul_le_mul_right _ hd)
          (hd.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
      _ = 2 ^ (n + (d + 1)) := by rw [pow_add, pow_succ]; ring
  rw [hset]
  refine setOf_exists_mem_NTIME hℓ (hV.comp_linear hpair)
    (C := A + B + 3 * 2 ^ (d + 1) + 7) fun n w hw => ?_
  have ha := hA n
  have hb := hB n
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  change w.length = 2 ^ (n + (d + 1)) at hw
  simp only [length_encProd, encUnary_apply, List.length_replicate, MultiTapeTM.encBits_apply,
    hw] at ha hb ⊢
  rw [pow_add 2 n (d + 1)]
  linarith only [ha, hb, hn, Nat.zero_le A, Nat.zero_le B,
    Nat.two_pow_pos n, Nat.two_pow_pos (d + 1)]

-- The corresponding bound in Frontier is private.
private theorem exists_le_fineCertLen (e c₀ : ℕ) :
    ∃ M, ∀ m, M ≤ m → c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀ ≤ certLen e m := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun m => 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e) (by fun_prop))
  refine ⟨max M₁ (2 * (c₀ + 1) * 2 ^ e), fun m hm => ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : 2 * (c₀ + 1) * 2 ^ e ≤ m := (le_max_right _ _).trans hm
  have hbig : 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e < 2 ^ m := hM₁ m hm₁
  have hpow_sz : 2 ^ (e * Nat.size (m + 1)) ≤ 2 ^ e * (m + 1) ^ e := by
    rw [mul_comm e, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by nat_log) e
  have hsub : e * Nat.size (m + 1) ≤ m := by
    have h1 : 1 ≤ 2 * (c₀ + 1) := by omega
    have h2 : 2 ^ e * (m + 1) ^ e ≤ 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e := by
      rw [mul_assoc (2 * (c₀ + 1))]
      exact Nat.le_mul_of_pos_left _ h1
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (lt_of_le_of_lt (hpow_sz.trans h2) hbig)).le
  have hdiv : 2 ^ m / (m + 1) ^ (e + 1) * (m + 1) ^ (e + 1) ≤ 2 ^ m :=
    Nat.div_mul_le_self _ _
  have hterm1 : 2 * (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) * (2 ^ e * (m + 1) ^ e)) ≤ 2 ^ m := by
    have hcoeff : 2 * c₀ * 2 ^ e ≤ m + 1 := by
      have : 2 * c₀ * 2 ^ e ≤ 2 * (c₀ + 1) * 2 ^ e :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc 2 * (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) * (2 ^ e * (m + 1) ^ e))
        = (2 * c₀ * 2 ^ e) * ((2 ^ m / (m + 1) ^ (e + 1)) * (m + 1) ^ e) := by ring
      _ ≤ (m + 1) * ((2 ^ m / (m + 1) ^ (e + 1)) * (m + 1) ^ e) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ m / (m + 1) ^ (e + 1) * (m + 1) ^ (e + 1) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ m := hdiv
  have hterm2 : 2 * (c₀ * (2 ^ e * (m + 1) ^ e)) ≤ 2 ^ m := by
    have hle : 2 * (c₀ * (2 ^ e * (m + 1) ^ e)) ≤ 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e := by
      have : 2 * c₀ ≤ 2 * (c₀ + 1) := by omega
      calc 2 * (c₀ * (2 ^ e * (m + 1) ^ e)) = (2 * c₀) * (2 ^ e * (m + 1) ^ e) := by ring
        _ ≤ (2 * (c₀ + 1)) * (2 ^ e * (m + 1) ^ e) := Nat.mul_le_mul_right _ this
        _ = 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e := by ring
    exact hle.trans hbig.le
  have hsum : (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀) * (2 ^ e * (m + 1) ^ e) ≤ 2 ^ m := by
    have : 2 * ((c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀) * (2 ^ e * (m + 1) ^ e)) =
        2 * (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) * (2 ^ e * (m + 1) ^ e)) +
          2 * (c₀ * (2 ^ e * (m + 1) ^ e)) := by ring
    omega
  have hmul : (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀) * 2 ^ (e * Nat.size (m + 1)) ≤
      certLen e m * 2 ^ (e * Nat.size (m + 1)) := by
    rw [certLen, ← pow_add, Nat.sub_add_cancel hsub]
    exact (Nat.mul_le_mul_left _ hpow_sz).trans hsum
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

private theorem disagree_of_verifier (e c : ℕ) {B : Set (List Bool)}
    {V : List Bool × List Bool → Bool} {d : ℕ}
    (hV : ComputableInOWithOutput V (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length))
    (hmem : ∀ y : List Bool, ∀ L, d * (2 ^ y.length / (y.length + 1) ^ (e + 1)) + d ≤ L →
      (y ∈ B ↔ ∃ w : List Bool, w.length = L ∧ V (y, w) = true)) (N₀ : ℕ) :
    ∃ n, N₀ ≤ n ∧ ¬ (n ∈ language e c ↔ input c n ∈ B) := by
  by_contra hcon
  push Not at hcon
  let β := budget e
  let L := certLen e
  let H := horizon c
  obtain ⟨c₂, ⟨k, Q, hfin, tm, htm⟩, -⟩ := hV
  have := Fintype.ofFinite Q
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  set code := eDesc (desc eS eBit tm) with hcode
  obtain ⟨M₁, hM₁⟩ := exists_le_fineCertLen e d
  set M := M₁ + 2 ^ c₂ + N₀ with hM
  have hsim (y v : List Bool) (hy : M ≤ y.length) (hv : v.length = L y.length) :
      lazyAccepts β code y v = V (y, v) := by
    have hbudget : c₂ * ((encProd encBits encBits (y, v)).length + 1) ≤ β y v := by
      have hsz : c₂ < Nat.size (y.length + 1) := Nat.lt_size.mpr (by omega)
      have hlen : (encProd encBits encBits (y, v)).length + 1 =
          2 * y.length + 2 + L y.length := by enc_len [hv]
      change _ ≤ (2 * y.length + 2 + L y.length) * (Nat.size (y.length + 1) + 1)
      rw [hlen, mul_comm c₂]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨hhalt, hout⟩ := (htm (y, v)).runFrom_of_le hbudget
    simp only [MultiTapeTM.encProd_apply, MultiTapeTM.encBits_apply,
      MultiTapeTM.encBool_apply] at hhalt hout
    exact lazyAccepts_desc eS tm β y v _ hhalt hout
  obtain ⟨w, hMP, hshort, hc, hinput⟩ := interval c code M
  set P := 2 * w.length + 1 with hP
  set E := H P with hE
  set x : ℕ → List Bool := fun m => delimit w ++ List.replicate (m - P) false
  have hxlen (m : ℕ) (hm : P ≤ m) : (x m).length = m := by
    simp only [x, List.length_append, length_delimit, List.length_replicate]
    omega
  have hPE : P + 1 < 2 ^ E := by
    have h1 : P + 1 ≤ 2 ^ (P + c) := by nat_log
    exact h1.trans_lt Nat.lt_two_pow_self
  set U := 2 ^ E - 1 with hU
  have hiff (m : ℕ) (hm : P ≤ m) (hmU : m ≤ U) :
      x m ∈ lazyLanguage β L H ↔
      ∃ v : List Bool, v.length = L m ∧ lazyAccepts β code (x m) v = true := by
    have hMm : M ≤ m := hMP.trans hm
    have hn : N₀ ≤ M := Nat.le_add_left _ _
    have ht : M₁ ≤ M := (Nat.le_add_right M₁ (2 ^ c₂)).trans (Nat.le_add_right _ _)
    have hagree := hcon m (hn.trans hMm)
    change input c m ∈ lazyLanguage β L H ↔ input c m ∈ B at hagree
    have hword : input c m = x m := hinput m hm (show m < 2 ^ E by omega)
    rw [hword] at hagree
    rw [hagree, hmem (x m) (L m) (by rw [hxlen _ hm]; exact hM₁ m (ht.trans hMm))]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [hsim (x m) v (by rw [hxlen _ hm]; exact hMm) (by rw [hxlen _ hm]; exact hv)]
  have hverifier (m : ℕ) (hm : P ≤ m) (v : List Bool) : lazyVerifier β L H (x m, v) =
      if Nat.size (m + 1) ≤ E then lazyAccepts β code (x m ++ [false]) v
      else if Nat.size m ≤ E then
        !(Cslib.BitString.enumList (L P)).any (lazyAccepts β code (delimit w))
      else false := by
    have hu : undelimit (x m) = w := undelimit_delimit_append _ _
    simp only [lazyVerifier, hu, hc, hshort, hxlen m hm, ← hP, ← hE, ↓reduceIte]
  have hstep (m : ℕ) (hm : P ≤ m) (hmU : m < U) :
      x m ∈ lazyLanguage β L H ↔ x (m + 1) ∈ lazyLanguage β L H := by
    have hsize : Nat.size (m + 1) ≤ E := Nat.size_le.mpr (by omega)
    have hnext : x m ++ [false] = x (m + 1) := by
      simp only [x, List.append_assoc, ← List.replicate_succ', show m - P + 1 = m + 1 - P by omega]
    rw [hiff (m + 1) (by omega) hmU, lazyLanguage, Set.mem_ofPred_eq, hxlen m hm]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    simp only [hverifier m hm v, hsize, ↓reduceIte, hnext]
  have hend : x U ∈ lazyLanguage β L H ↔ x P ∉ lazyLanguage β L H := by
    have hUP : P ≤ U := by omega
    have hsize₁ : ¬Nat.size (U + 1) ≤ E := by
      rw [Nat.size_le, hU, Nat.sub_add_cancel Nat.one_le_two_pow]
      exact lt_irrefl _
    have hsize₂ : Nat.size U ≤ E := Nat.size_le.mpr (by omega)
    have hbase : x P = delimit w := by simp [x]
    rw [hiff P le_rfl hUP, hbase, lazyLanguage, Set.mem_ofPred_eq]
    simp only [hverifier U hUP, hsize₁, hsize₂, ↓reduceIte, Bool.not_eq_true',
      List.any_eq_false, Cslib.BitString.mem_enumList, not_exists, not_and, Bool.not_eq_true]
    exact ⟨fun ⟨_, _, h⟩ v hv => h v hv,
      fun h => ⟨List.replicate _ false, List.length_replicate .., h⟩⟩
  have propagate (m : ℕ) (hm : P ≤ m) (hmU : m ≤ U) :
      x P ∈ lazyLanguage β L H ↔ x m ∈ lazyLanguage β L H := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (ih (Nat.le_of_succ_le hmU)).trans (hstep m hm hmU)
  exact iff_not_self ((propagate U (by omega) le_rfl).trans hend)

/-- A checker given the actual selected binary instance may err elsewhere. -/
theorem disagree_selected (e c : ℕ) {B : Set (List Bool)}
    (hB : B ∈ NTIME encBits fun n => 2 ^ n / (n + 1) ^ (e + 1)) (N₀ : ℕ) :
    ∃ n, N₀ ≤ n ∧ ¬ (n ∈ language e c ↔ input c n ∈ B) := by
  obtain ⟨V, d, hV, hmem⟩ := exists_verifier_of_mem_NTIME hB
  exact disagree_of_verifier e c (d := d) hV hmem N₀

theorem disagree (e c : ℕ) {B : Set ℕ}
    (hB : B ∈ NTIME encUnary fun n => 2 ^ n / (n + 1) ^ (e + 1)) (N₀ : ℕ) :
    ∃ n, N₀ ≤ n ∧ ¬ (n ∈ language e c ↔ n ∈ B) := by
  obtain ⟨V, d, hV, hmem⟩ := exists_verifier_of_mem_NTIME hB
  have hpair := (ComputableInOWithOutput.lengthUnary.comp_linear
    (ComputableInOWithOutput.fst encBits encBits)).prod
      (ComputableInOWithOutput.snd encBits encBits)
  have hV' : ComputableInOWithOutput (fun p : List Bool × List Bool => V (p.1.length, p.2))
      (encProd encBits encBits) encBool (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    (hV.comp_linear hpair).mono 2 (fun _ => by omega) (fun _ => by omega)
  have h := disagree_of_verifier e c (B := List.length ⁻¹' B) (d := d) hV'
    (fun y L hL => hmem y.length L
      (by simpa only [encUnary_apply, List.length_replicate] using hL)) N₀
  simpa only [Set.mem_preimage, length_input] using h

/-- Fine unary hierarchy with disagreement at arbitrarily large lengths. -/
theorem hierarchy :
    ∃ k : ℕ, ∃ A : Set ℕ, A ∈ NTIME encUnary (fun n => 2 ^ n) ∧
      ∀ B ∈ NTIME encUnary (fun n => 2 ^ n / (n + 1) ^ k),
        ∀ N₀ : ℕ, ∃ n, N₀ ≤ n ∧ ¬ (n ∈ A ↔ n ∈ B) := by
  obtain ⟨e, he⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c, hc⟩ := he e le_rfl
  exact ⟨e + 1, language e c, mem_of_fine (hc c le_rfl), fun _ hB => disagree e c hB⟩

end Jet.Unary
