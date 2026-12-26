import Front.MergeData

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem mergeRanks_time :
    ComputableInPolyTime (fun h : MergeMeta ↦ h.2.1.1) encMergeMeta encRankInput := by
  have tables := snd (encProd encUnary encNodeInput) encRouteTables
  unfold encRouteTables encRankData at tables
  exact tables.fst'.fst'

theorem metaIDs_time : ComputableInPolyTime metaIDs encMergeMeta (encList encNat) :=
  (snd (encList encNat) (encList encNat)).comp mergeRanks_time

theorem metaPlayers_time : ComputableInPolyTime metaPlayers encMergeMeta encUnary := by
  have depth := (fst (encProd encUnary encNodeInput) encRouteTables).fst'
  have limit := binary_two_pow.comp (unary_add' depth (const 1))
  have lt := binary_lt' (snd encNat encNat) (fst encNat encNat)
  exact length_list' (filterWith lt limit metaIDs_time)

theorem metaDims_time : ComputableInPolyTime metaDims encMergeMeta encDims := by
  have node := (fst (encProd encUnary encNodeInput) encRouteTables).snd'
  unfold encNodeInput at node
  have width := unary_sub' (unary_mul' (const 128) (unary_add' node.fst'.fst' (const 1)))
    (const 1)
  exact (metaPlayers_time.prod node.fst'.snd').prod width

theorem metaGroups_time : ComputableInPolyTime metaGroups encMergeMeta (encList encNat) :=
  groupIDs_time.comp (metaDims_time.prod metaIDs_time)

theorem metaMasks_time : ComputableInPolyTime metaMasks encMergeMeta encLabels :=
  subsetTable_time.comp mergeRanks_time

end Front
