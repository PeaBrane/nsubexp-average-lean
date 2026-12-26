import Front.RawProgram
import Front.ChildCorrect
import Front.NodeRule

namespace Front

theorem rawExpand_eq (f : RawSlot → ReadProduct RawSlot) (x : ReadProduct RawSlot) :
    rawExpand (fun s => encodeReads (f s)) (encodeReads x) =
      encodeReads (ReadProduct.substReads f x) := by
  cases x with
  | masked => rfl
  | reads xs =>
    have fst : Prod.fst ∘ encodeReads = ReadProduct.hasMask := by
      funext v
      cases v <;> rfl
    have snd : (fun x => (encodeReads x).2) = ReadProduct.slots := by
      funext v
      cases v <;> rfl
    rw [ReadProduct.substReads_reads]
    change rawFlatten false (xs.map (encodeReads ∘ f)) = _
    rw [← List.map_map, rawFlatten, List.any_map, List.flatMap_map, fst, snd, Bool.false_or]
    rw [apply_ite encodeReads]
    rfl

def resultGood (D : ℕ) : NodeProperty Result :=
  fun {I X J} _ _ _ _ {d _n _a} i c e U z =>
    ∃ (tree : Schedule d I X J U) (m : ℕ) (keys : tree.network.Key ≃ Fin m)
        (out : Points I X ≃ Fin (Nat.card (Points I X))),
      ChildCorrect tree.network D i c keys out z.1 ∧ z.2 = rawSerial tree i c e keys

theorem result_leaf {I X J : Type} [Fintype I] [Fintype X] [DecidableEq X] [Fintype J]
    {n a D : ℕ} (i : I ≃ Fin (2^0)) (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) (U : J → Finset X)
    (le : n ≤ D) (room : ∀ j, a ≤ (U j).card) :
    let data := nodeLeaf (nodeInput e c U, List.range (2^D))
    resultGood D i c e U (childLeaf data,rawLeaf data) := by
  intro data
  let u := i.symm ⟨0,by decide⟩
  have unique (v : I) : v = u := i.injective (Subsingleton.elim (α := Fin 1) _ _)
  have terms : Nat.card J = 2^a := by rw [Nat.card_congr e, Nat.card_fin]
  let tree : Schedule 0 I X J U := .leaf u unique (serial c id)
      (serial_nodup c id Function.injective_id) (serial_onto c) a terms room
  obtain ⟨m,keys,out,tab,rows⟩ := childLeaf_spec i c e U le room u
  obtain ⟨out',ok⟩ := rows.reindex (b := Nat.card (Points I X)) rfl
  refine ⟨tree,m,keys,out',ok,?_⟩
  change rawLeaf data = rawSerial tree i c e keys
  unfold rawSerial
  rw [rawLeaf, tab, serial_map]
  apply congrArg (serial keys)
  funext k
  have zero : (i u).val = 0 := by simp [u]
  have written : readSubset u (writeSet I k.2.val) = k.2.val := by
    ext x
    simp [readSubset, writeSet]
  change (false,[((e k.1).val,0,orderedLabel c k.2.val)]) =
    (false,[((e k.1).val,(i u).val,pointLabel i c (writeSet I k.2.val))])
  rw [zero,pointLabel_leaf i c u,written]

end Front
