import Front.MergeData
import Front.DecodedSpec

namespace Front

theorem mergeFacts {I X J : Type} [Fintype J] [DecidableEq X] {d n a l D : ℕ}
    (c : X ≃ Fin n) (e : J ≃ Fin (2 ^ a)) (U : J → Finset X)
    (r : Routing I X J d a l) (p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)) (tables : RouteTables)
    (small : 2 ^ (d+1) * n ≤ D) (dim : n = prefixWidth a + l)
    (gen : r.Generated e p (2 ^ D) tables) :
    let h : MergeMeta := ((d,nodeInput e c U),tables)
    2 ^ (prefixWidth a + 1) ≤ 2 ^ D ∧ metaPlayers h = 2^(d+1) ∧
    metaGroups h = serial (groupOrder d a) (fun g => (groupOrder d a g).val) ∧
    h.2.1.2 = serial p (fun s => selectorLabel a s.val) := by
  intro h
  have pos : 1 ≤ prefixWidth a := by unfold prefixWidth; omega
  have two : 2 ≤ 2^(d+1) := by
    have bound : d+1 < 2^(d+1) := Nat.lt_two_pow_self
    omega
  have room := (Nat.mul_le_mul_right n two).trans small
  have cap : 2^(d+1) ≤ 2^D :=
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans small).trans Nat.lt_two_pow_self.le
  have ids : metaIDs h = List.range (2^D) :=
    congrArg (fun x : RankData => x.1.2) gen.ranks
  have players : metaPlayers h = 2^(d+1) := by
    rw [metaPlayers, ids]
    change ((List.range (2^D)).filter fun j => decide (j < 2^(d+1))).length = _
    rw [takeIDs cap, List.length_range]
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega), players, ?_, ?_⟩
  · have bound : 2 ^ ((2^(d+1)-1)*prefixWidth a) ≤ 2 ^ D :=
      Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul (Nat.sub_le _ _) (by omega)).trans small)
    rw [metaGroups, players, ids]
    change groupIDs (2^(d+1)) (prefixWidth a) (List.range (2^D)) = _
    rw [groupIDs, takeIDs bound, serial_indices]
  · have ranks := gen.ranks
    rw [gen.order] at ranks
    change tables.1.2 = _
    simp only [ranks, rankData, selectorLabel]

end Front
