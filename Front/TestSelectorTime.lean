import Front.MaskProgram
import Front.ShuffleTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem hitMask_time :
    ComputableInPolyTime (fun z : (SubsetLabel × SubsetLabel) × SubsetLabel ↦
      hitMask z.1.1 z.1.2 z.2)
      (encProd (encProd encSubsetLabel encSubsetLabel) encSubsetLabel) encBool := by
  let pair := encProd (encList encNat) (encList encNat)
  let arg := encProd pair (encList encNat)
  have masks := (fst arg encNat).fst'
  have i := snd arg encNat
  have witness : ComputableInPolyTime (fun b : Bool × Bool ↦ b.1 && !b.2)
      (encProd encBool encBool) encBool := of_finite _
  have test := witness.comp ((decide_mem masks.snd' i).prod (decide_mem masks.fst' i))
  have hit := anyWithInput (test := fun z : (SubsetLabel × SubsetLabel) × SubsetLabel ↦
    fun j : ℕ ↦ decide (j ∈ z.1.2) && !(decide (j ∈ z.1.1))) (snd pair (encList encNat)) test
  have xy := fst pair encSubsetLabel
  have either : ComputableInPolyTime (fun b : Bool × Bool ↦ b.1 || b.2)
      (encProd encBool encBool) encBool := of_finite _
  exact either.comp ((xy.fst'.decide_eq' xy.snd').prod hit)

private theorem testSelector_time :
    ComputableInPolyTime (fun z : LabelList × SubsetLabel ↦ testSelector z.1 z.2)
      (encProd encLabels encSubsetLabel) encBool := by
  let arg := encProd encLabels encSubsetLabel
  let pair := encProd encSubsetLabel encSubsetLabel
  have ms := fst (encList encSubsetLabel) encSubsetLabel
  have s := (fst arg pair).snd'
  have test := hitMask_time.comp ((snd arg pair).prod s)
  exact allWithInput (test := fun z : LabelList × SubsetLabel ↦
    fun p : SubsetLabel × SubsetLabel ↦ hitMask p.1 p.2 z.2) (pairs_time ms ms) test

theorem validSelectors_time :
    ComputableInPolyTime (fun z : LabelList × LabelList ↦ validSelectors z.1 z.2)
      (encProd encLabels encLabels) encLabels :=
  filterWith testSelector_time (fst encLabels encLabels) (snd encLabels encLabels)

end Front
