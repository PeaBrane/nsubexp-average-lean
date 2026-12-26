import Front.OutputKeys
import Front.OutputSources
import Front.ResultLimit

namespace Front
open SumsOfProducts
variable {p m : ℕ} (h : Fits p) (tree : CoreSchedule p)

def outputSlot (s : SlotPattern p) :=
  rawRequest (Equiv.refl _) (Equiv.refl _) (outputTermOrder p) s.1 s.2.1 s.2.2

theorem outputInstruction_eq (s : SlotPattern p) :
    outputInstruction p (outputSlot s) =
      (true, (0,s.2.1.val), (numberKey s.1.2.1,numberKey s.1.2.2),
        sources h s.2.2,boolsOf s.1.1) := by
  simp only [outputInstruction,outputSlot,rawRequest,Equiv.refl_apply,
    outputKeys_eq,outputSources_eq h,outputBits_eq]
  erw [takeIDs (k := s.2.1.val) (N := blockCount p) s.2.1.isLt.le, List.length_range]

theorem outputEntry_eq (k : tree.network.Key) (i : Fin (blockCount p)) :
    outputEntry p (encodeReads (tree.requests (rawRequest (Equiv.refl _) (Equiv.refl _)
      (outputTermOrder p)) k)) i.val = instruction h tree (k,i) := by
  have req := tree.requests_map (fun j u x => (j,u,x)) outputSlot k
  have eq : (encodeReads (tree.requests (rawRequest (Equiv.refl _) (Equiv.refl _)
      (outputTermOrder p)) k)).2 = (patternTable tree k).slots.map outputSlot := by
    have slots (r : ReadProduct RawSlot) : (encodeReads r).2 = r.slots := by cases r <;> rfl
    rw [slots,← ReadProduct.slots_map]
    exact congrArg ReadProduct.slots req
  rw [outputEntry,eq,List.length_map,List.getD_eq_getElem?_getD,List.getElem?_map]
  dsimp only [instruction]
  by_cases hi : i.val < (patternTable tree k).slots.length
  · simp only [if_pos hi,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
      outputInstruction_eq h]
  · simp only [if_neg hi,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.map_none]

theorem outputTemplate_eq (keys : tree.network.Key ≃ Fin m) :
    outputTemplate p (rawSerial tree (Equiv.refl _) (Equiv.refl _) (outputTermOrder p) keys) =
      rowTemplate h keys := by
  change _ = serial (blockOrder keys (Equiv.refl (Fin (blockCount p)))) (instruction h tree)
  unfold outputTemplate rawSerial
  erw [serial_flat,serial_keys keys _,List.flatMap_map]
  apply congrArg (List.flatMap · (serial keys id))
  funext k
  exact ofFn_map_range _ _ (outputEntry_eq h tree k)

theorem finishResult_eq (z : Result) (ok : AtRoot (resultGood (coreBits p)) (outputTermOrder p) z) :
    CompilesAt h (finishResult ((p,List.range (2^coreBits p)),z)) := by
  obtain ⟨tree,m,keys,out,rows,raw⟩ := ok
  have sz : Nat.card (CoreWords p) = 2 ^ coreBits p := by
    rw [Nat.card_eq_fintype_card,core_card]
  obtain ⟨final,good⟩ := rows.reindex sz
  refine ⟨tree,m,keys,final,?_,good.2.2⟩
  change outputTemplate p z.2 = _
  rw [raw]
  exact outputTemplate_eq h tree keys

end Front
