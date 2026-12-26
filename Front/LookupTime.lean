import Front.BranchLookup
import Front.MergeTime
import Front.PlanTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem selectorAt_time :
    ComputableInPolyTime (fun z : MergeMeta × ℕ => selectorAt z.1 z.2)
      (encProd encMergeMeta encNat) encSubsetLabel := by
  have h := fst encMergeMeta encNat
  unfold encMergeMeta encRouteTables encRankData at h
  exact listGetD_binary (encA := encSubsetLabel) [] h.snd'.fst'.snd' (snd encMergeMeta encNat)

theorem maskAt_time :
    ComputableInPolyTime (fun z : MergeMeta × ℕ => maskAt z.1 z.2)
      (encProd encMergeMeta encNat) encSubsetLabel := by
  have h := fst encMergeMeta encNat
  unfold encMergeMeta encRouteTables encLabels at h
  exact listGetD_binary (encA := encSubsetLabel) [] h.snd'.snd'.fst' (snd encMergeMeta encNat)

theorem viewAt_time :
    ComputableInPolyTime (fun z : MergeMeta × ℕ => viewAt z.1 z.2)
      (encProd encMergeMeta encNat) encSubsetLabel := by
  have h := fst encMergeMeta encNat
  unfold encMergeMeta encRouteTables encLabels at h
  exact listGetD_binary (encA := encSubsetLabel) [] h.snd'.snd'.snd' (snd encMergeMeta encNat)

theorem liftSlot_time {A : Type} {v : A ↪ List Bool} {z : A → BranchArgs} {x : A → RawSlot}
    {b : A → Bool} {j s : A → ℕ} (hz : ComputableInPolyTime z v encBranchArgs)
    (hx : ComputableInPolyTime x v encRawSlot) (hb : ComputableInPolyTime b v encBool)
    (hj : ComputableInPolyTime j v encNat) (hs : ComputableInPolyTime s v encNat) :
    ComputableInPolyTime (fun a => liftSlot (z a) (x a) (b a) (j a) (s a)) v encRawSlot := by
  unfold encBranchArgs at hz
  unfold encRawSlot at hx
  have h := hz.fst'.fst'
  have dims := metaDims_time.comp h
  unfold encDims at dims
  have q := unary_to_binary.comp dims.snd'
  have l := unary_to_binary.comp (unary_sub' dims.fst'.snd' dims.snd')
  have tag := hs.prod (viewAt_time.comp (h.prod hs))
  have data := (q.prod l).prod (hz.fst'.snd'.prod (hx.snd'.snd'.prod tag))
  have label := decodedLabel_time.comp (dims.fst'.prod data)
  have bit := ComputableInPolyTime.ite (encMid := encNat) hb (const 1) (const 0)
  have player := binary_add' (binary_mul' hx.snd'.fst' (const 2)) bit
  exact hj.prod (player.prod label)

end Front
