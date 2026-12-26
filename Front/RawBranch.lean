import Front.RawProgram
import Front.Traversal

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- Outer group, branch (joint or side, then side bit), target subset. -/
abbrev BranchArgs := (MergeMeta × ℕ) × (Bool × Bool) × SubsetLabel
abbrev RawStep := BranchArgs → RawSlot → ReadProduct RawSlot
abbrev RawSiblings := RawTable × RawTable × RawTable

def encBranchArgs := encProd (encProd encMergeMeta encNat)
  (encProd (encProd encBool encBool) encSubsetLabel)
def encRawSiblings := encProd encRawTable (encProd encRawTable encRawTable)

def StepTime (f : RawStep) :=
  ComputableInPolyTime (fun z : BranchArgs × RawSlot => encodeReads (f z.1 z.2))
    (encProd encBranchArgs encRawSlot) encRawProduct

def rawBranch (f : RawStep) (b : MergeMeta × ℕ) (tag : Bool × Bool)
    (masks : LabelList) (table : RawTable) : RawTable :=
  (pairs masks table).map fun a =>
    rawExpand (fun s => encodeReads (f (b,tag,a.1) s)) a.2

def rawGroup (f : RawStep) (b : MergeMeta × ℕ) (w : RawSiblings) : RawTable :=
  rawBranch f b (false,false) (metaMasks b.1) w.1 ++
  rawBranch f b (false,true) (metaMasks b.1) w.2.1 ++
  rawBranch f b (true,false) b.1.2.1.2 w.2.2

def rawMerge (f : RawStep) (h : MergeMeta) (w : RawSiblings) :=
  (metaGroups h).flatMap fun g => rawGroup f (h,g) w

def compilerTraversal (f : RawStep) : Traversal Result where
  leaf z := (childLeaf z,rawLeaf z)
  merge z :=
    let h := (z.1,z.2.1)
    let w := z.2.2
    (childMerge (h,w.1.1,w.2.1.1,w.2.2.1),rawMerge f h (w.1.2,w.2.1.2,w.2.2.2))

end Front
