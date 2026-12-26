import Jet.BranchTypes
import Jet.EvenAmp
import Jet.EvidenceList
import Jet.RootMachine

/-! Polynomial-time verification of the even branch, with one certificate per address. -/

namespace Jet.Chain

open Cslib MCSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def entryTest {W : Tester} {c : ℕ} (R : Runner W c) (a : EvenInput)
    (z : List Bool) (q : PrenexCNF) : Bool :=
  rootTest R a.1 a.2.1 a.2.2.1 q (tableValue a.2.2.2.2.1 z)
    (a.2.2.2.2.2.getD (addr z) ([], []))

private theorem poly_entryTest {W : Tester} {c : ℕ} (R : Runner W c) :
    ComputableInPolyTime
      (fun p : EvenInput × List Bool × PrenexCNF ↦ entryTest R p.1 p.2.1 p.2.2)
      (encProd encEvenInput (encProd encBits encPrenexCNF)) encBool := by
  have a := fst encEvenInput (encProd encBits encPrenexCNF)
  have pair := snd encEvenInput (encProd encBits encPrenexCNF)
  have tables := a.snd'.snd'.snd'.snd'
  exact poly_rootTest R a.fst' a.snd'.fst' a.snd'.snd'.fst' pair.snd'
    (poly_tableValue tables.fst' pair.fst') (poly_evidenceAt tables.snd' pair.fst')

private def entryArgs (a : EvenInput) := (sampleBits a.1 a.2.1, a.2.2.1)

private theorem poly_entryArgs :
    ComputableInPolyTime entryArgs encEvenInput (encProd encUnary encUnary) := by
  have a : ComputableInPolyTime id encEvenInput encEvenInput := id'
  exact (poly_sampleBits a.fst' a.snd'.fst').prod a.snd'.snd'.fst'

private abbrev AmpInput := (ℕ × ℕ) × List Bool × List Bool
private abbrev encAmpInput := encProd (encProd encUnary encUnary) (encProd encBits encBits)

private def checkEven (K : ℕ) (check : EvenInput → Bool) (amp : AmpInput → Bool)
    (a : EvenInput) : Bool :=
  let b := sampleBits a.1 a.2.1
  let k := 3 * (b + 1)
  let p := a.2.2.1
  let word := a.2.2.2.1
  let T := a.2.2.2.2.1
  decide (T.length = clippedPow k p) && (check a && amp ((k, clippedPow (b / K) p), T, word))

private theorem poly_checkEven (K : ℕ) {check : EvenInput → Bool} {amp : AmpInput → Bool}
    (hc : ComputableInPolyTime check encEvenInput encBool)
    (ha : ComputableInPolyTime amp encAmpInput encBool) :
    ComputableInPolyTime (checkEven K check amp) encEvenInput encBool := by
  have b := poly_entryArgs.fst'
  have p := poly_entryArgs.snd'
  have a : ComputableInPolyTime id encEvenInput encEvenInput := id'
  have word := a.snd'.snd'.snd'.fst'
  have table := a.snd'.snd'.snd'.snd'.fst'
  have k := unary_mul' (const 3) (unary_add' b (const 1))
  have size := (length_bits_comp table).decide_eq' (poly_clippedPow k p)
  have value := ha.comp ((k.prod (poly_clippedPow_div K b p)).prod (table.prod word))
  exact bool_and' size (bool_and' hc value)

/-- Check the proposed table at every address, then evaluate its amplification on the word. -/
theorem even_checker {W : Tester} {c : ℕ} (R : Runner W c) (K : ℕ)
    {r : List Bool → PrenexCNF} (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    Nonempty (EvenChecker W r c K) := by
  obtain ⟨check, hc, checked⟩ :=
    exists_checkAddresses hr poly_entryArgs (test := entryTest R) (poly_entryTest R)
  obtain ⟨amp, ha, value⟩ := even_amp
  refine ⟨⟨checkEven K check amp, poly_checkEven K hc ha, ?_⟩⟩
  intro h t p word room short long
  have spec (T : List Bool) (As : List Evidence) :
      checkEven K check amp (h, t, p, word, T, As) = true ↔
        T.length = 2 ^ (3 * (sampleBits h t + 1)) ∧
        (∀ z : List Bool, z.length = 3 * (sampleBits h t + 1) →
          rootTest R h t p (r (paddedAddress (sampleBits h t) z)) (tableValue T z)
            (As.getD (addr z) ([], [])) = true) ∧
        amp ((3 * (sampleBits h t + 1), 2 ^ (sampleBits h t / K)), T, word) = true := by
    have entries := checked (h, t, p, word, T, As) (sampleBits h t) p rfl room.addresses
    simp only [checkEven, Bool.and_eq_true, decide_eq_true_eq, clippedPow_eq room.addresses,
      clippedPow_div_eq K room.sample, entries, entryTest]
  constructor
  · intro T As ok
    obtain ⟨size, roots, out⟩ := (spec T As).mp ok
    obtain ⟨pad, x, eq, good⟩ := (value size long).mp out
    refine ⟨pad, x, eq, T, size, ?_, good⟩
    intro z hz
    exact (rootTest_spec R _ (tableValue T z) room (short z hz)).1 _ (roots z hz)
  · rintro ⟨pad, x, eq, T, size, roots, good⟩
    obtain ⟨As, small, each, valid⟩ := packEvidence
      (P := fun z A ↦ rootTest R h t p (r (paddedAddress (sampleBits h t) z))
        (tableValue T z) A = true) room.addresses
      (fun z hz ↦ (rootTest_spec R _ (tableValue T z) room (short z hz)).2 (roots z hz))
    refine ⟨T, As, (spec T As).mpr ⟨size, valid, ?_⟩, size.le.trans room.addresses, small, each⟩
    exact (value size long).mpr ⟨pad, x, eq, good⟩

end Jet.Chain
