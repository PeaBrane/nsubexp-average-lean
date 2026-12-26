import Front.NodeProgram
import Front.LeafCompiler
import Front.TreeLeaf

namespace Front

theorem nodeLeaf_spec {J X : Type} [Fintype X] [DecidableEq X] [Fintype J] {a n N : ℕ}
    (e : J ≃ Fin (2 ^ a)) (c : X ≃ Fin n) (U : J → Finset X) :
    nodeLeaf (nodeInput e c U, List.range N) = leafData U c (serial c id) e N := by
  simp only [nodeLeaf, nodeInput, orderedSets, taggedViews_serial, orderedLabel, leafData,
    serial_coords, omList]

private theorem serial_of_entries {A B : Type} {n : ℕ} (f : A ≃ Fin n) (u : A → B)
    (ys : List B) (len : ys.length = n) (entry : ∀ x, ys[(f x).val]? = some (u x)) :
    ys = serial f u := by
  refine List.ext_getElem (len.trans (serial_length f u).symm) fun i hi _ ↦ ?_
  let j : Fin n := ⟨i, by omega⟩
  have h : ys[i]? = some (u (f.symm j)) := by
    simpa only [Equiv.apply_symm_apply] using entry (f.symm j)
  rw [List.getElem?_eq_getElem hi] at h
  simp only [serial, List.getElem_ofFn]
  exact Option.some.inj h

theorem nodeLeaf_rows {I J X : Type} [Fintype X] [DecidableEq X] [Fintype J] {a n D : ℕ}
    (e : J ≃ Fin (2 ^ a)) (c : X ≃ Fin n) (U : J → Finset X) (le : n ≤ D)
    (room : ∀ j, a ≤ (U j).card) (i : I) (unique : ∀ k, k = i) :
    let data := nodeLeaf (nodeInput e c U, List.range (2 ^ D))
    ∃ (m : ℕ) (keys : LeafIndex U ≃ Fin m) (out : Points I X ≃ Fin (2 ^ n)),
      (tabulateLeaf data).1.1 =
        serial keys (labelTerm U (fun x ↦ (c x).val) (serial c id) (fun j ↦ (e j).val)) ∧
      (tabulateLeaf data).1.2 = serial out (fun x ↦ orderedLabel c (readSubset i x)) ∧
      (Network.base i (serial c id) U).BoundedRows D 0 (buildLeaf data) keys out := by
  dsimp only
  rw [nodeLeaf_spec]
  have terms : Nat.card J = 2 ^ a := by rw [Nat.card_congr e, Nat.card_fin]
  have big : 2 ^ n ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) le
  obtain ⟨m, keys, out, _, bound, labels, entries, depth, width, impl⟩ :=
    buildLeaf_spec U c (serial c id) e (2 ^ D) (serial_length c id) (serial_onto c)
      big a terms room i unique
  have len : (tabulateLeaf (leafData U c (serial c id) e (2 ^ D))).1.2.length = 2 ^ n := by
    obtain ⟨_, _, f, order⟩ := leafData_order U c (serial c id) e (2 ^ D)
      (serial_length c id) (serial_onto c) big
    rw [order]
    exact serial_length f (labelSet (fun x ↦ (c x).val) (serial c id))
  have fits : FitsRows m (2 ^ n) (2 ^ n) (buildLeaf (leafData U c (serial c id) e (2 ^ D))) :=
    ⟨bound, le_rfl, width⟩
  refine ⟨m, keys, out, labels, serial_of_entries out _ _ len entries,
    depth.le.trans ?_, fits.mono ?_, impl⟩
  · simp only [depthLimit, pow_zero, one_mul]
    omega
  · simp only [widthFactor, pow_zero, mul_one]
    omega

end Front
