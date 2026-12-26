import Front.RawBranch
import Front.RawReadTime
import Front.ChildTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem rawBranch_time (f : RawStep) (hf : StepTime f) (tag : Bool × Bool)
    {X : Type} {v : X ↪ List Bool} {b : X → MergeMeta × ℕ}
    {masks : X → LabelList} {table : X → RawTable}
    (hb : ComputableInPolyTime b v (encProd encMergeMeta encNat))
    (hm : ComputableInPolyTime masks v encLabels)
    (ht : ComputableInPolyTime table v encRawTable) :
    ComputableInPolyTime (fun x ↦ rawBranch f (b x) tag (masks x) (table x)) v encRawTable := by
  let param := encProd encMergeMeta encNat
  let entry := encProd encSubsetLabel encRawProduct
  have x := snd param entry
  have args := (fst param entry).prod
    ((const (encOut := encProd encBool encBool) tag).prod x.fst')
  have run := rawExpand_time (v := encBranchArgs)
    (f := fun a s ↦ encodeReads (f a s)) hf
  unfold encLabels at hm
  unfold encRawTable at ht
  exact ComputableInPolyTime.mapWith (run.comp (args.prod x.snd')) hb (pairs_time hm ht)

private theorem rawGroup_time (f : RawStep) (hf : StepTime f) :
    ComputableInPolyTime (fun z : (MergeMeta × RawSiblings) × ℕ ↦ rawGroup f (z.1.1,z.2) z.1.2)
      (encProd (encProd encMergeMeta encRawSiblings) encNat) (encList encRawProduct) := by
  have arg := fst (encProd encMergeMeta encRawSiblings) encNat
  have h := arg.fst'
  have w := arg.snd'
  have b := h.prod (snd (encProd encMergeMeta encRawSiblings) encNat)
  have masks := metaMasks_time.comp h
  unfold encMergeMeta encRouteTables encRankData at h
  unfold encRawSiblings at w
  have left := rawBranch_time f hf (false,false) b masks w.fst'
  have right := rawBranch_time f hf (false,true) b masks w.snd'.fst'
  have joint := rawBranch_time f hf (true,false) b h.snd'.fst'.snd' w.snd'.snd'
  have sides := (listAppend encRawProduct).comp (left.prod right)
  exact (listAppend encRawProduct).comp (sides.prod joint)

private theorem rawMerge_time (f : RawStep) (hf : StepTime f) :
    ComputableInPolyTime (fun z : MergeMeta × RawSiblings ↦ rawMerge f z.1 z.2)
      (encProd encMergeMeta encRawSiblings) encRawTable := by
  have groups := metaGroups_time.comp (fst encMergeMeta encRawSiblings)
  exact flatMapWith (rawGroup_time f hf) id' groups

theorem compilerTraversal_time (f : RawStep) (hf : StepTime f) :
    (compilerTraversal f).Timed encResult := by
  refine ⟨childLeaf_time.prod rawLeaf_time, ?_⟩
  have arg : ComputableInPolyTime id (encMerge encResult) (encMerge encResult) := id'
  unfold encMerge at arg
  have h := arg.fst'.prod arg.snd'.fst'
  have w := arg.snd'.snd'
  unfold encResult at w
  have codes := w.fst'.fst'.prod (w.snd'.fst'.fst'.prod w.snd'.snd'.fst')
  have tables := w.fst'.snd'.prod (w.snd'.fst'.snd'.prod w.snd'.snd'.snd')
  exact (childMerge_time.comp (h.prod codes)).prod ((rawMerge_time f hf).comp (h.prod tables))

end Front
