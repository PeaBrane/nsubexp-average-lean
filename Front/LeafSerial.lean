import Front.SubsetLabel
import Front.SerialGroup
import Front.LeafCorrect

namespace Front

variable {J X R I : Type} [Fintype X] [DecidableEq X]
  (U : J → Finset X) {n m : ℕ} (e : LeafIndex U ≃ Fin n) (f : Finset X ≃ Fin m)
  (coord : X → ℕ) (xs : List X) (term : J → ℕ) (t : ℕ)

def leafInput : LeafInput :=
  ((serial e (labelTerm U coord xs term), serial f (labelSet coord xs)), xs.map coord, t)

theorem leafProgram_eq [DecidableEq J] (hc : Function.Injective coord)
    (cover : ∀ x, x ∈ xs) (hj : Function.Injective term) (hn : 0 < n) :
    leafProgram (leafInput U e f coord xs term t) =
      leafRows U e f (serial e id) (e.symm ⟨0,hn⟩) xs t := by
  let u := labelTerm U coord xs term
  let v := labelSet coord xs
  let d := e.symm ⟨0,hn⟩
  have hu := labelTerm_injective U coord xs term hc cover hj
  have hv := labelSet_injective coord xs hc cover
  have front := listed_eq e u hu coord (visibleGate U) subTerm xs
    (subTerm_label U coord xs term hc cover)
  have back := listed_eq f v hv coord subsetGate addSubset xs.reverse
    (addSubset_label coord xs hc cover)
  have mid := listTotals_eq e f u v (fun a => a.2.val) Prod.snd hu hv (fun _ => rfl) d t
  have at_zero : (serial e u).getD 0 (0,[]) = u d := by
    have h : 0 < (serial e u).length := by rw [serial_length]; exact hn
    rw [← List.getElem_eq_getD (h := h) (0,[])]
    simp [serial, d, List.getElem_ofFn]
  change (listed (serial e u) subTerm (xs.map coord) ++
    listTotals Prod.snd (serial e u) (serial f v) ((serial e u).getD 0 (0,[])) t) ++
    listed (serial f v) addSubset (xs.map coord).reverse = _
  rw [at_zero, ← List.map_reverse, front, mid, back]
  rfl

theorem leafProgram_eval [DecidableEq J] [Fintype J] [CommRing R]
    (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs) (hj : Function.Injective term)
    (hn : 0 < n) (len : n ≤ 2 ^ t) (z : ℕ → R) (i : I) (x : Points I X) :
    evalRow (leafProgram (leafInput U e f coord xs term t)) z (f (readSubset i x)).val =
      leafFinish i xs U (fun a => z (e a).val) x := by
  rw [leafProgram_eq U e f coord xs term t hc cover hj hn]
  exact leafRows_eval _ _ _ _ _ _ _ (serial_nodup e id Function.injective_id)
    (serial_onto e) ((serial_length e id).le.trans len) z i x

end Front
