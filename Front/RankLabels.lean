import Front.RankProgram

namespace Front

variable {X : Type} [DecidableEq X] (coord : X → ℕ) (xs : List X)

def slotLabel (p : RankSlot (Finset X)) : RankKey := (p.1, labelSet coord xs p.2)

theorem slotLabel_injective (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs) :
    Function.Injective (slotLabel coord xs) := by
  intro a b h
  exact Prod.ext (congrArg (fun k : RankKey => k.1) h) (labelSet_injective coord xs hc cover (congrArg (fun k : RankKey => k.2) h))

theorem labelSet_length (nd : xs.Nodup) (cover : ∀ x, x ∈ xs) (s : Finset X) :
    (labelSet coord xs s).length = s.card := by
  have uniq := List.Nodup.filter (fun x ↦ decide (x ∈ s)) nd
  have same : (xs.filter fun x ↦ decide (x ∈ s)).toFinset = s := by
    ext x
    simp [cover x]
  rw [labelSet, List.length_map, ← List.toFinset_card_of_nodup uniq, same]

theorem init_label (nd : xs.Nodup) (cover : ∀ x, x ∈ xs) (k i : ℕ)
    (a : RankSlot (Finset X)) :
    rankInit List.length k i (slotLabel coord xs a) =
      mapGate (slotLabel coord xs) (rankInit Finset.card k i a) := by
  simp only [rankInit, slotLabel, labelSet_length coord xs nd cover]
  split_ifs <;> rfl

theorem accumulate_label (nd : xs.Nodup) (cover : ∀ x, x ∈ xs) (k : ℕ)
    (a : RankSlot (Finset X)) :
    rankAccumulate List.length k (slotLabel coord xs a) =
      mapGate (slotLabel coord xs) (rankAccumulate Finset.card k a) := by
  simp only [rankAccumulate, slotLabel, labelSet_length coord xs nd cover]
  split_ifs <;> rfl

theorem sweep_label (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs)
    (neg : Bool) (i : X) (a : RankSlot (Finset X)) :
    sweepKey neg (coord i) (slotLabel coord xs a) =
      mapGate (slotLabel coord xs) (rankSweep neg i a) := by
  have hm := mem_labelSet coord xs hc cover i a.2
  by_cases hi : i ∈ a.2
  · have drop : removeLabel (coord i) (labelSet coord xs a.2) =
        labelSet coord xs (a.2.erase i) := by
      have eq := addSubset_label coord xs hc cover i a.2
      rw [addSubset, if_pos (hm.mpr hi), subsetGate, if_pos hi] at eq
      exact congrArg (fun g : IndexedGate SubsetLabel ↦ g.2.2) eq
    simp [sweepKey, rankSweep, rankButterfly, slotLabel, hm.mpr hi, hi, drop]
    split_ifs <;> rfl
  · simp [sweepKey, rankSweep, rankButterfly, slotLabel, mt hm.mp hi, hi, mapGate, carry]

theorem multiply_label (a : RankSlot (Finset X)) :
    rankMultiply (slotLabel coord xs a) = mapGate (slotLabel coord xs) (rankMultiply a) := by
  by_cases h : a.1 = 3 <;> simp [rankMultiply, slotLabel, h, mapGate, carry]

end Front
