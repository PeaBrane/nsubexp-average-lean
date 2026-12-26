import Front.AcceptTime
import Front.LookupTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem prependRaw {X : Type} {e : X ↪ List Bool} {f : X → RawSlot}
    {l : X → List RawSlot} (hf : ComputableInPolyTime f e encRawSlot)
    (hl : ComputableInPolyTime l e (encList encRawSlot)) :
    ComputableInPolyTime (fun x => f x :: l x) e (encList encRawSlot) :=
  (ComputableInPolyTime.cons encRawSlot).comp (hf.prod hl)

theorem branchStep_time : StepTime branchStep := by
  have z := fst encBranchArgs encRawSlot
  have x := snd encBranchArgs encRawSlot
  have arg := z
  have slot := x
  unfold encBranchArgs at arg
  unfold encRawSlot at slot
  have h := arg.fst'.fst'
  have target := arg.snd'.snd'
  have dims := metaDims_time.comp h
  unfold encDims at dims
  have q := dims.snd'
  have shift := unary_to_binary.comp q
  have high := binary_shiftRight' slot.fst' shift
  have low := binary_mod_two_pow slot.fst' q
  have j := binary_shiftRight' high shift
  have t := binary_mod_two_pow high q
  have a := selectorAt_time.comp (h.prod low)
  have b := selectorAt_time.comp (h.prod t)
  have joint := jointAccept_time.comp
    (((maskAt_time.comp (h.prod j)).prod b).prod (a.prod target))
  have side := sideAccept_time.comp
    ((arg.snd'.fst'.snd'.prod (maskAt_time.comp (h.prod high))).prod (a.prod target))
  have two := prependRaw (liftSlot_time z x (const false) j t)
    (prependRaw (liftSlot_time z x (const true) j low) (const []))
  have one := prependRaw (liftSlot_time z x arg.snd'.fst'.snd' high low) (const [])
  have single := ComputableInPolyTime.ite (encMid := encRawProduct) side
    ((const false).prod one) (const (true,[]))
  have double := ComputableInPolyTime.ite (encMid := encRawProduct) joint
    ((const false).prod two) (const (true,[]))
  have run := ComputableInPolyTime.ite arg.snd'.fst'.fst' double single
  unfold StepTime branchStep
  simp only [apply_ite encodeReads]
  exact run

end Front
