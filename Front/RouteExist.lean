import Front.Schedule

namespace Front
open Finset

variable {I X J : Type} [Fintype I] [Fintype X] [Fintype J]
    {d a s : ℕ} (U : J → Finset X)

theorem Routing.supply (hi : Fintype.card I = 2 ^ (d+1))
    (hj : Fintype.card J = 2 ^ a) (hu : ∀ j, s ≤ (U j).card)
    (big : 8 * (a + prefixWidth a) ≤ s - prefixWidth a) :
    ∃ l, ∃ r : Routing I X J d a l,
      r.sels.card = 2 ^ prefixWidth a ∧
      (∀ v t, (s - prefixWidth a) / 4 ≤ (r.sideSets U v t).card) ∧
      (∀ t, (s - prefixWidth a) / 4 ≤ (r.jointSets U t).card) := by
  have pos : 0 < Fintype.card J := by rw [hj]; positivity
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp pos
  have width := (hu j).trans (card_le_univ _)
  have fit : prefixWidth a ≤ Fintype.card X := by
    have : 1 ≤ prefixWidth a := by unfold prefixWidth; omega
    omega
  let l := Fintype.card X - prefixWidth a
  let pair : I ≃ PairWords d := Fintype.equivOfCardEq (by
    rw [hi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ])
  let cut : X ≃ Prefix a ⊕ Fin l := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_sub_of_le fit).symm)
  obtain ⟨W,S,size,good⟩ := masks_for hj
  obtain ⟨labels⟩ := selector_ord size
  have hmap : ∀ k, s ≤ (mapOmissions cut U k).card := by
    intro k
    simpa only [mapOmissions, card_map] using hu k
  have small : S.card * Fintype.card J ≤ 2 ^ (a + prefixWidth a) := by
    rw [size, hj, pow_add, mul_comm]
  have big' : 8 * (a + prefixWidth a) ≤ s - Fintype.card (Prefix a) := by
    rw [Fintype.card_fin]
    exact big
  obtain ⟨u, hu'⟩ := fixed_views S (mapOmissions cut U) hmap big' small
  let r : Routing I X J d a l :=
    ⟨pair,cut,W,S,good,labels,u,univ.toList,nodup_toList _,fun _ => by simp⟩
  have side (v : Bool) (t : J × ↥S) :
      (s - prefixWidth a) / 4 ≤ (r.sideSets U v t).card := by
    have ge := sideSet_size (mapOmissions cut U t.1) (u t.2.val) v
    rw [Fintype.card_fin] at ge
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le_sub_right (hmap t.1) _).trans ge)
  refine ⟨l,r,size,side,?_⟩
  intro t
  change (s - prefixWidth a) / 4 ≤
    (jointHidden S u (mapOmissions cut U) t).card
  unfold jointHidden
  split
  · exact (side false (t.1,t.2.1)).trans (card_le_univ _)
  · rename_i ne
    have ge := hu' _ _ t.2.1.property t.2.2.property ne t.1
    rw [Fintype.card_fin] at ge
    exact ge

end Front
