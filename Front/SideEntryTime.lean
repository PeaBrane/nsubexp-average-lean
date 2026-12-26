import Front.HiddenProgram
import Front.MaskTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem sideEntry_time :
    ComputableInPolyTime (fun z : (Bool × SubsetLabel) × SubsetLabel × SubsetLabel ↦
      sideEntry z.1.1 z.1.2 z.2.1 z.2.2)
      (encProd (encProd encBool encSubsetLabel) (encProd encSubsetLabel encSubsetLabel))
      encSubsetLabel := by
  let sets := encProd encSubsetLabel encSubsetLabel
  let param := encProd encBool sets
  have p := fst param encNat
  have i := snd param encNat
  have j := binary_shiftRight' i (const 1)
  have omitted := decide_mem p.snd'.fst' j
  have bit := decide_mem p.snd'.snd' j
  have low := binary_testBit_binary i (const 0)
  have accept : ComputableInPolyTime (fun t : (Bool × Bool) × Bool × Bool ↦
      t.1.1 && (t.1.2 == (if t.2.1 then !t.2.2 else t.2.2)))
      (encProd (encProd encBool encBool) (encProd encBool encBool)) encBool := of_finite _
  have test := accept.comp ((omitted.prod low).prod (p.fst'.prod bit))
  have bx := fst (encProd encBool encSubsetLabel) sets
  have ov := snd (encProd encBool encSubsetLabel) sets
  exact filterWith test (bx.fst'.prod ov) bx.snd'

theorem jointEntry_time :
    ComputableInPolyTime (fun z : (SubsetLabel × SubsetLabel) × TermLabel × TermLabel ↦
      jointEntry z.1.1 z.1.2 z.2.1 z.2.2)
      (encProd (encProd encSubsetLabel encSubsetLabel) (encProd encTermLabel encTermLabel))
      encSubsetLabel := by
  have xs := fst (encProd encSubsetLabel encSubsetLabel) (encProd encTermLabel encTermLabel)
  have tags := snd (encProd encSubsetLabel encSubsetLabel) (encProd encTermLabel encTermLabel)
  unfold encTermLabel at tags
  have left := sideEntry_time.comp (((const false).prod xs.fst').prod
    (xs.snd'.prod tags.fst'.snd'))
  have both := sideEntry_time.comp (((const true).prod left).prod
    (xs.snd'.prod tags.snd'.snd'))
  have run := ComputableInPolyTime.ite (tags.fst'.fst'.decide_eq' tags.snd'.fst') xs.fst' both
  simp only [Function.comp_def, decide_eq_true_eq] at run
  exact run

end Front
