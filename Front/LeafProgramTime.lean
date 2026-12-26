import Front.GroupTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {X : Type} {x : X ↪ List Bool}

theorem singletonRow_time {f : X → RowLayer}
    (h : ComputableInPolyTime f x encRowLayer) :
    ComputableInPolyTime (fun z => [f z]) x encRowCode :=
  ComputableInPolyTime.mapWith (fst encRowLayer encBool) h (const [false])

theorem appendRows_time {f g : X → RowCode}
    (hf : ComputableInPolyTime f x encRowCode) (hg : ComputableInPolyTime g x encRowCode) :
    ComputableInPolyTime (fun z => f z ++ g z) x encRowCode :=
  (listAppend encRowLayer).comp (hf.prod hg)

theorem listTotals_time {keys : X → List TermLabel} {outs : X → List SubsetLabel}
    {d : X → TermLabel} {t : X → ℕ}
    (hk : ComputableInPolyTime keys x (encList encTermLabel))
    (ho : ComputableInPolyTime outs x (encList encSubsetLabel))
    (hd : ComputableInPolyTime d x encTermLabel)
    (ht : ComputableInPolyTime t x encUnary) :
    ComputableInPolyTime (fun z => listTotals Prod.snd (keys z) (outs z) (d z) (t z)) x
      encRowCode := by
  have front := fst (encProd x encUnary) encTermLabel
  have step := addAt_time (hk.comp front.fst') front.snd' (snd (encProd x encUnary) encTermLabel)
  have last := first_time (hk.comp (fst x encSubsetLabel)) (hd.comp (fst x encSubsetLabel))
    (snd x encSubsetLabel)
  exact appendRows_time
    (listed_time (g := fun z => (groupByKey Prod.snd (keys z)).addAt)
      hk (ComputableInPolyTime.range.comp ht) step)
    (singletonRow_time (numbered_time (g := fun z => (groupByKey Prod.snd (keys z)).first (d z))
      hk ho last))

theorem leafProgram_time : ComputableInPolyTime leafProgram encLeafInput encRowCode := by
  let ab := encProd (encList encTermLabel) (encList encSubsetLabel)
  let cd := encProd (encList encNat) encUnary
  have keys := (fst ab cd).fst'
  have outs := (fst ab cd).snd'
  have xs := (snd ab cd).fst'
  have depth := (snd ab cd).snd'
  have zero := listGetD_binary (encA := encTermLabel) (0,[]) keys (const 0)
  have front := listed_time (g := fun _ => subTerm) keys xs
    (subTerm_time.comp ((fst (encProd encLeafInput encNat) encTermLabel).snd'.prod
      (snd (encProd encLeafInput encNat) encTermLabel)))
  have back := listed_time (g := fun _ => addSubset) outs ((listReverse encNat).comp xs)
    (addSubset_time.comp ((fst (encProd encLeafInput encNat) encSubsetLabel).snd'.prod
      (snd (encProd encLeafInput encNat) encSubsetLabel)))
  exact appendRows_time (appendRows_time front (listTotals_time keys outs zero depth)) back

end Front
