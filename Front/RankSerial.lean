import Front.RankLabels
import Front.RankKeys

namespace Front

variable {X : Type} [DecidableEq X] {m : ℕ} (f : Finset X ≃ Fin m)
    (coord : X → ℕ) (xs : List X)

private theorem reset_label (a : RankSlot (Finset X)) :
    resetRank (slotLabel coord xs a) = mapGate (slotLabel coord xs) (resetRank a) := by
  by_cases h : a.1 = 5 <;> simp [slotLabel, resetRank, carry, clearGate, h, mapGate]

private theorem finish_label (s : Finset X) :
    finishRank (labelSet coord xs s) = mapGate (slotLabel coord xs) (finishRank s) := rfl

theorem pairProgram_eq (hc : Function.Injective coord) (nd : xs.Nodup)
    (cover : ∀ x, x ∈ xs) (p : ℕ × ℕ) :
    pairProgram (serial (bankOrder f) (slotLabel coord xs)) (xs.map coord) p =
      indexCode (bankOrder f) id (pairGates xs p) := by
  let u := slotLabel coord xs
  let e := bankOrder f
  have hu := slotLabel_injective coord xs hc cover
  have init := numbered_eq e e u u hu _ _ (init_label coord xs nd cover p.1 p.2)
  have move (neg : Bool) := listed_eq e u hu coord _ _ xs (sweep_label coord xs hc cover neg)
  have mul := numbered_eq e e u u hu _ _ (multiply_label coord xs)
  have add := numbered_eq e e u u hu _ _ (accumulate_label coord xs nd cover p.1)
  rw [pairProgram, init, move false, mul, move true, add]
  simp only [indexCode, pairGates, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, id_eq, e]

theorem rankProgram_eq (hc : Function.Injective coord) (nd : xs.Nodup)
    (cover : ∀ x, x ∈ xs) :
    rankProgram (xs.map coord) (serial f (labelSet coord xs)) = rankRows f xs := by
  let e := bankOrder f
  let u := slotLabel coord xs
  have keys : rankKeys (serial f (labelSet coord xs)) = serial e u :=
    rankKeys_serial _ _
  have hu := slotLabel_injective coord xs hc cover
  have init := numbered_eq e e u u hu _ _ (reset_label coord xs)
  have out := numbered_eq e f u (labelSet coord xs) hu _ _ (finish_label coord xs)
  have mid : pairProgram (serial e u) (xs.map coord) =
      fun p => indexCode e id (pairGates xs p) :=
    funext (pairProgram_eq f coord xs hc nd cover)
  simp only [rankProgram, keys, List.length_map, init, mid, out]
  simp only [rankRows, rankSequence, indexCode, List.map_flatMap, Function.comp_def, e]

end Front
