import Jet.Challenge
import Jet.EnumSeed

/-! The verifier enumerates every seed using the same accepted table and
the same tuple. Hardness is never tested by the verifier. -/
namespace Jet.Chain
open Cslib MCSP Turing.MultiTapeTM ComputableInPolyTime

private def args (W : Tester) (c : ℕ) (x : RunInput) :=
  (((W.bits x.1, x.2.2.2.2.1 * fieldWidth c (sampleBits x.1 x.2.1)),
    x.2.2.2.2.2.1.1),x.2.2.1)

private def validTable (W : Tester) (x : RunInput) : Bool :=
  let T := x.2.2.2.2.2.1.1
  decide (T.length = clippedPow (W.bits x.1) x.2.2.1) && W.V (x.1,T)

private def oneSeed (c : ℕ) (x : RunInput) :=
  challenge c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

private theorem args_time (W : Tester) (c : ℕ) :
    ComputableInPolyTime (args W c) encRunInput
      (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) := by
  have a : ComputableInPolyTime id encRunInput encRunInput := id'
  have k := poly_testerBits W a.fst'
  have w := poly_fieldWidth c (poly_sampleBits a.fst' a.snd'.fst')
  have m := a.snd'.snd'.snd'.snd'
  exact ((k.prod (unary_mul' m.fst' w)).prod m.snd'.fst'.fst').prod a.snd'.snd'.fst'

private theorem validTable_time (W : Tester) :
    ComputableInPolyTime (validTable W) encRunInput encBool := by
  have a : ComputableInPolyTime id encRunInput encRunInput := id'
  have T := a.snd'.snd'.snd'.snd'.snd'.fst'.fst'
  have n := poly_clippedPow (poly_testerBits W a.fst') a.snd'.snd'.fst'
  exact bool_and.comp (((length_bits_comp T).decide_eq' n).prod (W.poly.comp (a.fst'.prod T)))

private theorem oneSeed_time (c : ℕ) :
    ComputableInPolyTime (fun x : RunInput × List Bool => oneSeed c x.1 x.2)
      (encProd encRunInput encBits) encBool := by
  have a := fst encRunInput encBits
  have q := a.snd'.snd'.snd'
  exact poly_challenge c a.fst' a.snd'.fst' a.snd'.snd'.fst' q.fst' q.snd'.fst'
    q.snd'.snd'.fst' q.snd'.snd'.snd' (snd encRunInput encBits)

theorem runner (W : Tester) (c : ℕ) : Nonempty (Runner W c) := by
  obtain ⟨check,time,spec⟩ := exists_checkSamples (test := oneSeed c)
    (args_time W c) (oneSeed_time c)
  refine ⟨fun x => validTable W x && check x,
    bool_and.comp ((validTable_time W).prod time), ?_⟩
  intro h t p q m A claim room len hm rep x
  let hw := fieldWidth_ne c (sampleBits h t)
  let input : RunInput := (h,t,p,q,m,A,vec hw (index q) x)
  have valid : validTable W input = true ↔ W.accepts h A.1 := by
    simp only [validTable, input, clippedPow_eq room.table, Bool.and_eq_true, decide_eq_true_eq,
      Tester.accepts]
  change (validTable W input && check input) = true ↔ _
  rw [Bool.and_eq_true, valid, Passes]
  refine and_congr_right fun ok => ?_
  rw [spec input (W.bits h) (m * fieldWidth c (sampleBits h t)) A.1 p rfl ok.1
    (room.seeds m (hm.trans len))]
  rw [and_iff_right rep.localDepth]
  exact forall_congr' fun z => challenge_eq room hm rep x _

end Jet.Chain
