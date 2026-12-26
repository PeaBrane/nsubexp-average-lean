import Front.RankProgram

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem bankOrder_index {A : Type} {m : ℕ} (f : A ≃ Fin m) (b : Fin 6) (s : A) :
    (bankOrder f (b, s)).val = b.val * m + (f s).val := by
  change (f s).val + m * b.val = _
  rw [Nat.add_comm, Nat.mul_comm]

theorem rankKeys_serial {A : Type} {m : ℕ} (f : A ≃ Fin m) (u : A → SubsetLabel) :
    rankKeys (serial f u) = serial (bankOrder f) (fun p ↦ (p.1, u p.2)) := by
  have banks : List.finRange 6 = List.ofFn (fun b : Fin 6 ↦ b) := by decide
  unfold rankKeys serial
  rw [List.flatMap_def, List.ofFn_mul]
  apply congrArg List.flatten
  rw [banks, List.map_ofFn]
  apply congrArg List.ofFn
  funext b
  change (List.ofFn fun i ↦ u (f.symm i)).map (fun s ↦ (b, s)) = _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let k : Fin (6 * m) := ⟨b.val * m + i.val, by
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.isLt)
    rw [Nat.succ_mul] at h
    omega⟩
  have idx : (bankOrder f).symm k = (b, f.symm i) := by
    apply (bankOrder f).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [bankOrder_index, Equiv.apply_symm_apply]
  change (b, u (f.symm i)) = (((bankOrder f).symm k).1, u ((bankOrder f).symm k).2)
  rw [idx]

theorem rankKeys_time :
    ComputableInPolyTime rankKeys (encList encSubsetLabel) (encList encRankKey) := by
  have pair : ComputableInPolyTime id (encProd encBank encSubsetLabel) encRankKey := id'
  have row : ComputableInPolyTime (fun z : List SubsetLabel × Fin 6 ↦ z.1.map (z.2, ·))
      (encProd (encList encSubsetLabel) encBank) (encList encRankKey) :=
    ComputableInPolyTime.mapWith pair (snd (encList encSubsetLabel) encBank)
      (fst (encList encSubsetLabel) encBank)
  exact flatMapWith row id' (const (List.finRange 6))

theorem rankPairs_time :
    ComputableInPolyTime rankPairs encUnary (encList encRankPair) := by
  have pair : ComputableInPolyTime id (encProd encUnary encUnary) encRankPair := id'
  have k := snd encUnary encUnary
  have row : ComputableInPolyTime (fun z : ℕ × ℕ ↦ (List.range (z.2 + 1)).map (z.2, ·))
      (encProd encUnary encUnary) (encList encRankPair) :=
    ComputableInPolyTime.mapWith pair k (ComputableInPolyTime.range.comp (unary_add' k (const 1)))
  have arg : ComputableInPolyTime id encUnary encUnary := id'
  exact flatMapWith row arg (ComputableInPolyTime.range.comp (unary_add' arg (const 1)))

end Front
