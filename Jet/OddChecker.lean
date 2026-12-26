import Jet.BranchTypes
import Jet.OddMachine
import Jet.EvenAmp

/-! The odd branch uses one table and one tuple for all points queried by the word. -/

namespace Jet.Chain

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {W : Tester} {c : ℕ}

private def oddJob (i : OddInput) (Y : Words) : RunInput :=
  (i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2.2, Y)

private def oddRun (R : Runner W c) (K : ℕ) (i : OddInput) : Bool :=
  let b := sampleBits i.1 i.2.1
  let d := depthCap i.1 i.2.1
  let s := clippedPow (c * b) i.2.2.1
  let M := clippedPow (d / K) i.2.2.1
  let u := arity i.2.2.2.1
  let w := fieldWidth c b
  let m := i.2.2.2.2.1
  let word := i.2.2.2.2.2.1
  let Z := i.2.2.2.2.2.2.2
  bitCodec.okTuple u w d m Z &&
    ((oddVecs u w s M word).all (fun Y ↦ R.run (oddJob i Y)) &&
      oddEval bitCodec u w s M word (Z.getD m []))

private theorem oddRun_time (R : Runner W c) (K : ℕ) :
    ComputableInPolyTime (oddRun R K) encOddInput encBool := by
  have i : ComputableInPolyTime (fun x : OddInput ↦ x) encOddInput encOddInput := id'
  have h := i.fst'
  have t := i.snd'.fst'
  have p := i.snd'.snd'.fst'
  have q := i.snd'.snd'.snd'.fst'
  have m := i.snd'.snd'.snd'.snd'.fst'
  have word := i.snd'.snd'.snd'.snd'.snd'.fst'
  have A := i.snd'.snd'.snd'.snd'.snd'.snd'
  have b := poly_sampleBits h t
  have d := poly_depthCap h t
  have s := poly_clippedPow_mul c b p
  have M := poly_clippedPow_div K d p
  have u := arity_time.comp q
  have w := poly_fieldWidth c b
  have ok := bitCodec.okTuplePoly u w d m A.snd'
  have vecs := poly_oddVecs u w s M word
  have get := fst encOddInput encWords
  have tail := (m.comp get).prod ((A.comp get).prod (snd encOddInput encWords))
  have middle := (p.comp get).prod ((q.comp get).prod tail)
  have job := (h.comp get).prod ((t.comp get).prod middle)
  have tests := allWithInput (test := fun x Y ↦ R.run (oddJob x Y)) vecs (R.poly.comp job)
  have out := poly_oddEval bitCodec u w s M word (getBundlePoly A.snd' m)
  exact bool_and' ok (bool_and' tests out)

private theorem oddRun_iff (R : Runner W c) (K : ℕ) {h t p : ℕ} {q : PrenexCNF} {m : ℕ}
    {A : Evidence} {claim : ℕ → Fn (Coord q) (BinaryField (fieldWidth c (sampleBits h t)))}
    (room : Room W c h t p) (hq : (stages q).length ≤ 2 ^ (c * sampleBits h t))
    (hm : m ≤ (stages q).length)
    (rep : bitCodec.RepresentsTuple (fieldWidth_ne c (sampleBits h t)) (index q)
      claim (depthCap h t) m A.2)
    (pad : ℕ) (x : BitString (oddArity (arity q) (fieldWidth c (sampleBits h t))
      (2 ^ (c * sampleBits h t)) (depthCap h t / K) + pad)) :
    oddRun R K (h, t, p, q, m, List.ofFn x, A) = true ↔
      (∀ i, Passes W h (fieldWidth_ne c (sampleBits h t)) (nodes c (sampleBits h t))
        (last q) (stages q) m (depthCap h t) A.1 claim
        (query (fieldWidth_ne c (sampleBits h t)) (index q) (2 ^ (c * sampleBits h t))
          (depthCap h t / K) pad x i)) ∧
      oddOutput (fieldWidth_ne c (sampleBits h t)) (index q) (2 ^ (c * sampleBits h t))
        (depthCap h t / K) pad (claim m) x = true := by
  dsimp only [oddRun, oddJob]
  rw [clippedPow_eq room.stages, clippedPow_div_eq K room.depth, Bool.and_eq_true,
    and_iff_right rep.ok, Bool.and_eq_true, List.all_eq_true,
    oddEval_eq (rep.2 m le_rfl) (2 ^ (c * sampleBits h t)) (depthCap h t / K) pad x]
  refine and_congr ?_ Iff.rfl
  refine (oddVecs_forall (fieldWidth_ne c (sampleBits h t)) (index q)
    (2 ^ (c * sampleBits h t)) (depthCap h t / K) pad x
    (fun Y ↦ R.run (h, t, p, q, m, A, Y) = true)).trans ?_
  exact forall_congr' fun i ↦ R.spec (A := A) room hq hm rep _

private theorem odd_reps_pos {w : ℕ} (hw : w ≠ 0) (s M : ℕ) : 0 < Odd.reps w s M :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 12) (Nat.pos_of_ne_zero hw))
    (Nat.succ_pos s)) (Nat.succ_pos _)

/-- A uniform checker for all odd words, with bounded evidence for every positive instance. -/
theorem odd_checker (R : Runner W c) (K : ℕ) : Nonempty (OddChecker W c K) := by
  refine ⟨⟨oddRun R K, oddRun_time R K, ?_⟩⟩
  intro h t p q m word room hq hm hsize
  constructor
  · intro A ok
    obtain ⟨pad, x, rfl⟩ := acceptsPadded_of_length hsize
    have checked : bitCodec.okTuple (arity q) (fieldWidth c (sampleBits h t))
        (depthCap h t) m A.2 = true := by
      dsimp only [oddRun] at ok
      simp only [Bool.and_eq_true] at ok
      exact ok.1
    obtain ⟨claim, rep, _⟩ :=
      CircuitCodec.exists_of_okTuple (fieldWidth_ne c (sampleBits h t)) (index q) checked
    exact ⟨pad, x, rfl, A.1, claim, (oddRun_iff R K (A := A) room hq hm rep pad x).mp ok⟩
  · rintro ⟨pad, x, rfl, T, claim, passes, out⟩
    have pos := odd_reps_pos (fieldWidth_ne c (sampleBits h t)) (2 ^ (c * sampleBits h t))
      (2 ^ (depthCap h t / K))
    have first := passes ⟨0, pos⟩
    obtain ⟨Z, _, rep, size⟩ := bitCodec.completeTuple (index q) (claim := claim) first.2.1
    refine ⟨(T, Z), (oddRun_iff R K (A := (T, Z)) room hq hm rep pad x).mpr ⟨passes, out⟩,
      first.1.1.le.trans room.table, ?_⟩
    exact size.trans (room.tuple m (hm.trans hq) (arity q) ((arity_le q).trans hq))

end Jet.Chain
