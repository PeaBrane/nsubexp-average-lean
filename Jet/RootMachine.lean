import Jet.VerifierTypes
import Jet.RoundWord

/-! # Verifying the bit reported by one full chain at its zero input -/

namespace Jet.Chain

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def rootReport (w : ℕ) (q : PrenexCNF) (bit : Bool) (Z : Bundles) (X : Words) : Bool :=
  decide (bit = (gate q && decide (readClaim bitCodec Z (stages q).length X = fieldOne w)))

variable {W : Tester} {c : ℕ}

/-- Validate a single tuple, run the sampled verifier on it, and use the same tuple for the bit. -/
def rootTest (R : Runner W c) (h t p : ℕ) (q : PrenexCNF) (bit : Bool) (A : Evidence) : Bool :=
  let w := fieldWidth c (sampleBits h t)
  let m := (stages q).length
  let X := List.replicate (arity q) (fieldZero w)
  bitCodec.okTuple (arity q) w (depthCap h t) m A.2 &&
    (R.run (h, t, p, q, m, A, X) && rootReport w q bit A.2 X)

theorem poly_rootTest (R : Runner W c) {α : Type} {enc : α ↪ List Bool}
    {h t p : α → ℕ} {q : α → PrenexCNF} {bit : α → Bool} {A : α → Evidence}
    (hh : ComputableInPolyTime h enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encPrenexCNF)
    (hb : ComputableInPolyTime bit enc encBool) (hA : ComputableInPolyTime A enc encEvidence) :
    ComputableInPolyTime (fun i ↦ rootTest R (h i) (t i) (p i) (q i) (bit i) (A i))
      enc encBool := by
  have hm : ComputableInPolyTime (fun i ↦ (stages (q i)).length) enc encUnary := by
    simpa only [Function.comp_apply, instructions, List.length_map] using
      length_list' (instructions_time.comp hq)
  have hu := arity_time.comp hq
  have hw := poly_fieldWidth c (poly_sampleBits hh ht)
  have hX := replicate hu (poly_fieldZero hw)
  have tuple := bitCodec.okTuplePoly hu hw (poly_depthCap hh ht) hm hA.snd'
  have run := R.poly.comp
    (hh.prod (ht.prod (hp.prod (hq.prod (hm.prod (hA.prod hX))))))
  have value := poly_readClaim bitCodec hA.snd' hm hX
  have output := bool_and' (gate_time.comp hq) (value.decide_eq' (poly_fieldOne hw))
  exact bool_and' tuple (bool_and' run (hb.decide_eq' output))

private theorem root_origin {w : ℕ} (hw : w ≠ 0) (q : PrenexCNF) :
    List.replicate (arity q) (fieldZero w) = vec hw (index q) (embed (fun _ ↦ false)) := by
  unfold vec
  apply List.ext_getElem
  · rw [List.length_replicate, List.length_ofFn]
  · intro i hi hi'
    simp only [List.getElem_replicate, List.getElem_ofFn]
    exact fieldZero_eq hw

private theorem rootReport_iff {w d : ℕ} {hw : w ≠ 0} {Z : Bundles} (q : PrenexCNF)
    (bit : Bool) {claim : ℕ → Fn (Coord q) (BinaryField w)}
    (rep : bitCodec.RepresentsTuple hw (index q) claim d (stages q).length Z) :
    rootReport w q bit Z (vec hw (index q) (embed (fun _ ↦ false))) = true ↔
      reports q claim bit := by
  have value : readClaim bitCodec Z (stages q).length (vec hw (index q) (embed (fun _ ↦ false))) =
      fieldWord hw (claim (stages q).length (embed (fun _ ↦ false))) :=
    (rep.2 _ le_rfl).eval_vec _
  rw [rootReport, decide_eq_true_eq, value, fieldOne_eq hw, Bool.eq_iff_iff,
    Bool.and_eq_true, decide_eq_true_eq, fieldWord_inj, reports]

variable {h t p : ℕ}

private theorem rootTest_iff (R : Runner W c) (q : PrenexCNF) (bit : Bool)
    (room : Room W c h t p) (len : (stages q).length ≤ 2 ^ (c * sampleBits h t))
    {A : Evidence} {claim : ℕ → Fn (Coord q) (BinaryField (fieldWidth c (sampleBits h t)))}
    (rep : bitCodec.RepresentsTuple (fieldWidth_ne c (sampleBits h t)) (index q) claim
      (depthCap h t) (stages q).length A.2) :
    rootTest R h t p q bit A = true ↔
      Passes W h (fieldWidth_ne c (sampleBits h t)) (nodes c (sampleBits h t))
        (last q) (stages q) (stages q).length (depthCap h t) A.1 claim (embed (fun _ ↦ false)) ∧
      reports q claim bit := by
  simp only [rootTest, rep.ok, Bool.true_and, Bool.and_eq_true,
    root_origin (fieldWidth_ne c (sampleBits h t)) q]
  exact and_congr (R.spec (q := q) (A := A) room len le_rfl rep _) (rootReport_iff q bit rep)

/-- Any accepted evidence certifies the reported bit. Every semantic witness can be encoded
within the supplied room, including both levels of circuit list framing. -/
theorem rootTest_spec (R : Runner W c) (q : PrenexCNF) (bit : Bool)
    (room : Room W c h t p) (len : (stages q).length ≤ 2 ^ (c * sampleBits h t)) :
    (∀ A, rootTest R h t p q bit A = true →
      RootBit W h (depthCap h t) (fieldWidth_ne c (sampleBits h t)) (nodes c (sampleBits h t))
        q bit) ∧
    (RootBit W h (depthCap h t) (fieldWidth_ne c (sampleBits h t)) (nodes c (sampleBits h t))
        q bit → ∃ A, rootTest R h t p q bit A = true ∧ smallEvidence p A) := by
  constructor
  · intro A accepted
    have checked := accepted
    simp only [rootTest, Bool.and_eq_true] at checked
    obtain ⟨claim, rep, _⟩ := CircuitCodec.exists_of_okTuple (fieldWidth_ne c (sampleBits h t))
      (index q) checked.1
    exact ⟨A.1, claim, (rootTest_iff R q bit room len (A := A) rep).mp accepted⟩
  · rintro ⟨T, claim, pass, reported⟩
    obtain ⟨Z, _, rep, small⟩ := bitCodec.completeTuple (index q) pass.2.1
    refine ⟨(T, Z), (rootTest_iff R q bit room len (A := (T, Z)) rep).mpr ⟨pass, reported⟩,
      pass.1.1.le.trans room.table, ?_⟩
    exact small.trans (room.tuple _ len _ ((arity_le q).trans len))

end Jet.Chain
