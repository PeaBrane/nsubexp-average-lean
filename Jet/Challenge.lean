import Jet.WordWalk
import Jet.LastWord
import Jet.RoundWord
import Jet.VerifierTypes

/-!
# One sampled challenge of the suffix test

Each round checks two consecutive claims from the same tuple. After the last update,
compare the zeroth claim with the terminal polynomial at the resulting point.
-/

namespace Jet.Chain

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def terminalCheck (w p : ℕ) (q : PrenexCNF) (Z : Bundles) (X : Words) : Bool :=
  decide (readClaim bitCodec Z 0 X = lastWord w p q X)

/-- Run the sampled field letters through the compiled suffix. The caller validates the
tuple and the table that generated the sample. -/
def challenge (c h t p : ℕ) (q : PrenexCNF) (m : ℕ) (A : Evidence) (X : Words)
    (y : List Bool) : Bool :=
  let b := sampleBits h t
  let w := fieldWidth c b
  let s := clippedPow (c * b) p
  let ops := instructions (index q) (stages q)
  walkWords ops m X (chunks m w y) (roundWord bitCodec w p s A.2 ops)
    (terminalCheck w p q A.2)

theorem poly_challenge (c : ℕ) {α : Type} {enc : α ↪ List Bool}
    {h t p m : α → ℕ} {q : α → PrenexCNF} {A : α → Evidence} {X : α → Words}
    {y : α → List Bool}
    (hh : ComputableInPolyTime h enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) (hq : ComputableInPolyTime q enc encPrenexCNF)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encEvidence)
    (hX : ComputableInPolyTime X enc encWords) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun i ↦ challenge c (h i) (t i) (p i) (q i) (m i) (A i) (X i) (y i))
      enc encBool := by
  have hb := poly_sampleBits hh ht
  have hw := poly_fieldWidth c hb
  have hs := poly_clippedPow_mul c hb hp
  have hops := instructions_time.comp hq
  have hletters := chunks_poly hm hw hy
  let e := encProd encUnary (encProd encWords encBits)
  have u := fst enc e
  have v := snd enc e
  have hpass := poly_roundWord bitCodec (hw.comp u) (hp.comp u) (hs.comp u)
    (hA.snd'.comp u) (hops.comp u) v.fst' v.snd'.fst' v.snd'.snd'
  have a := fst enc encWords
  have state := snd enc encWords
  have hread := poly_readClaim bitCodec (hA.snd'.comp a) (const 0) state
  have hend := poly_lastWord (hw.comp a) (hp.comp a) (hq.comp a) state
  exact poly_walkWords
    (P := fun i ↦ roundWord bitCodec (fieldWidth c (sampleBits (h i) (t i))) (p i)
      (clippedPow (c * sampleBits (h i) (t i)) (p i)) (A i).2
      (instructions (index (q i)) (stages (q i))))
    (Q := fun i ↦ terminalCheck (fieldWidth c (sampleBits (h i) (t i))) (p i) (q i) (A i).2)
    hops hm hX hletters hpass (hread.decide_eq' hend)

private theorem terminalCheck_eq {w p d : ℕ} {q : PrenexCNF} {Z : Bundles}
    {f : Fn (Coord q) (BinaryField w)} (hw : w ≠ 0) (hp : 2 ^ w ≤ p)
    (rep : bitCodec.Represents hw (index q) f d (Z.getD 0 []))
    (x : Point (Coord q) (BinaryField w)) :
    terminalCheck w p q Z (vec hw (index q) x) = true ↔ f x = last q x := by
  have hread : readClaim bitCodec Z 0 (vec hw (index q) x) = fieldWord hw (f x) :=
    rep.eval_vec x
  rw [terminalCheck, decide_eq_true_eq, hread, lastWord_eq hw hp, fieldWord_inj]

/-- Exact semantics of the challenge for the represented tuple, including an empty suffix. -/
theorem challenge_eq {W : Tester} {c h t p : ℕ} {q : PrenexCNF} {m : ℕ} {A : Evidence}
    {claim : ℕ → Fn (Coord q) (BinaryField (fieldWidth c (sampleBits h t)))}
    (room : Room W c h t p) (hm : m ≤ (stages q).length)
    (rep : bitCodec.RepresentsTuple (fieldWidth_ne c (sampleBits h t)) (index q)
      claim (depthCap h t) m A.2)
    (x : Point (Coord q) (BinaryField (fieldWidth c (sampleBits h t))))
    (y : BitString (m * fieldWidth c (sampleBits h t))) :
    challenge c h t p q m A (vec (fieldWidth_ne c (sampleBits h t)) (index q) x)
      (List.ofFn y) = true ↔
      (test (last q) (stages q) claim (atSites (nodes c (sampleBits h t)) (stages q) claim)).accepts
        m x ((BitString.pointEquiv (BinaryField.equivBits
          (fieldWidth_ne c (sampleBits h t))).toEquiv).symm y) := by
  let b := sampleBits h t
  let w := fieldWidth c b
  have hw := fieldWidth_ne c b
  let P := roundWord bitCodec w p (2 ^ (c * b)) A.2 (instructions (index q) (stages q))
  let Q := terminalCheck w p q A.2
  let T := test (last q) (stages q) claim (atSites (nodes c b) (stages q) claim)
  unfold challenge
  dsimp only
  rw [clippedPow_eq room.stages, chunks_ofFn hw]
  refine walkWords_iff hw (index q) (ops := stages q) (T := T) (P := P) (Q := Q)
    hm rfl ?_ ?_ x ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm y)
  · intro j hj z a
    exact roundWord_eq (claim := claim) (Z := A.2) (ops := stages q) room.field
      (rep.2 j hj.le) (rep.2 (j + 1) hj) (hj.trans_le hm) (last q) z a
  · intro z
    change terminalCheck w p q A.2 (vec hw (index q) z) = true ↔
      claim 0 z = truth (last q) (stages q) 0 z
    rw [truth_zero]
    exact terminalCheck_eq (Z := A.2) hw room.field (rep.2 0 (Nat.zero_le _)) z

end Jet.Chain
