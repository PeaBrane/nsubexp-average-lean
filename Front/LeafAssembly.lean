import Front.LeafSerial
import Front.TermSet
import Front.SubsetTable
import Front.SerialExist

namespace Front

variable {X J : Type} [Fintype X] [DecidableEq X] (U : J → Finset X)
  {l k : ℕ} (c : X ≃ Fin l) (xs : List X) (j : J ≃ Fin k) (N : ℕ)

def leafData : LeafData :=
  let coord := fun i => (c i).val
  (xs.map coord, omList U coord xs (fun a => (j a).val) j, List.range N)

theorem leafData_order (len : xs.length = l) (cover : ∀ i, i ∈ xs) (big : 2 ^ l ≤ N) :
    ∃ (n : ℕ) (e : LeafIndex U ≃ Fin n) (f : Finset X ≃ Fin (2 ^ l)),
      tabulateLeaf (leafData U c xs j N) =
        leafInput U e f (fun i => (c i).val) xs (fun a => (j a).val) l := by
  let coord := fun i => (c i).val
  let term := fun a => (j a).val
  have hc : Function.Injective coord := fun _ _ h => c.injective (Fin.ext h)
  have hj : Function.Injective term := fun _ _ h => j.injective (Fin.ext h)
  obtain ⟨f,outs⟩ := subsetTable_serial c xs len N big
  have nd := termList_nodup U coord xs term j f hc cover hj
  have mem := termList_mem U coord xs term j f hc cover
  obtain ⟨e,keys⟩ := serial_exists (labelTerm U coord xs term)
    (labelTerm_injective U coord xs term hc cover hj) _ nd mem
  refine ⟨_,e,f,?_⟩
  change tabulateLeaf (leafData U c xs j N) = leafInput U e f coord xs term l
  simp only [tabulateLeaf, leafData, leafInput, List.length_map, len, outs, keys]
  rfl

include c in
theorem leafData_count [Fintype J] (a : ℕ) (terms : Nat.card J = 2 ^ a)
    (room : ∀ r, a ≤ (U r).card) {n : ℕ} (e : LeafIndex U ≃ Fin n) :
    0 < n ∧ n ≤ 2 ^ l := by
  rw [Nat.card_eq_fintype_card] at terms
  have len := (Fintype.card_congr c).trans (Fintype.card_fin _)
  have card := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have bound := leaf_volume terms U room
  rw [← leafIndex_card, card, len] at bound
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by rw [terms]; exact Nat.two_pow_pos a)
  let key : LeafIndex U := ⟨r, ∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  exact ⟨(Nat.zero_le _).trans_lt (e key).isLt, bound⟩

end Front
