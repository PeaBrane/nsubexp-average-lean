import Front.SelectorSpec
import Front.OrientationSpec
import Front.IndexBits

namespace Front
open Finset

variable {I X J : Type} [Fintype J] {d a l s N : ℕ}

/-- The order of the selectors also numbers their binary prefixes.
Mask entries are used through membership tests. -/
structure Routing.Generated (r : Routing I X J d a l) (e : J ≃ Fin (2 ^ a))
    (p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)) (N : ℕ) (out : RouteTables) : Prop where
  order : r.order = serial (slotIndex a) id
  ranks : out.1 = rankData (slotIndex a) r.order N r.sels p
  numbers : ∀ c, bitNumber (r.labels c) = p c
  masks : ∃ ms : J → SubsetLabel, out.2.1 = serial e ms ∧
    ∀ j i, (slotIndex a i).val ∈ ms j ↔ i ∈ r.masks j
  views : out.2.2 = serial p (fun c => viewLabel Fin.val (List.finRange l) (r.orient c.val))

/-- Produce the three routing tables at one internal node. The algorithm
takes the suffix omissions in term order, and needs no code or selector advice. -/
theorem buildRoute_spec (pair : I ≃ PairWords d) (cut : X ≃ Prefix a ⊕ Fin l)
    (e : J ≃ Fin (2 ^ a)) (U : J → Finset X) (hu : ∀ j, s ≤ (U j).card)
    (big : 8 * (a + prefixWidth a) ≤ s - prefixWidth a)
    (width : 2 ^ (prefixWidth a + 1) ≤ N) (fit : 2 ^ l ≤ N) :
    ∃ (r : Routing I X J d a l) (p : ↥r.sels ≃ Fin (2 ^ prefixWidth a)),
      r.pair = pair ∧ r.cut = cut ∧
      r.Generated e p N
        (buildRoute (((a,List.range N),l),suffixLabels e (mapOmissions cut U))) ∧
      (∀ v t, (s - prefixWidth a) / 4 ≤ (r.sideSets U v t).card) ∧
      (∀ t, (s - prefixWidth a) / 4 ≤ (r.jointSets U t).card) := by
  have enough : 2 ^ (64 * (a+1)) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by unfold prefixWidth; omega)).trans width
  obtain ⟨W,ms,raw,mem,far⟩ := buildMasks_spec a N enough
  obtain ⟨S,p,good,sel⟩ := buildSelectors_spec a N width W ms mem far
  have ok (C : Finset (Slots a)) (hc : C ∈ S) : SelectorAdmissible (fun j => W (e j)) C :=
    fun i j ne => good C hc (e i) (e j) (e.injective.ne ne)
  have hmap (j : J) : s ≤ (mapOmissions cut U j).card := by
    simpa only [mapOmissions, card_map] using hu j
  obtain ⟨u,run,joint⟩ := buildOrientations_spec e (mapOmissions cut U) hmap big fit p
    (serial p (fun c => selectorLabel a c.val)) (serial_length _ _)
  let num := Equiv.ofBijective _ (bitNumber_bijective (prefixWidth a))
  let r : Routing I X J d a l :=
    ⟨pair,cut,fun j => W (e j),S,ok,p.trans num.symm,u,serial (slotIndex a) id,
      serial_nodup _ _ Function.injective_id,serial_onto _⟩
  have side (v : Bool) (t : J × ↥S) :
      (s - prefixWidth a) / 4 ≤ (r.sideSets U v t).card := by
    have ge := sideSet_size (mapOmissions cut U t.1) (u t.2.val) v
    rw [Fintype.card_fin] at ge
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le_sub_right (hmap t.1) _).trans ge)
  refine ⟨r,p,rfl,rfl,?_,side,?_⟩
  · unfold buildRoute
    dsimp only
    rw [raw, sel, run]
    refine ⟨rfl,?_,fun c => num.apply_symm_apply (p c),?_,?_⟩
    · change ((List.range (prefixWidth a + 1), List.range N), _) =
        rankData (slotIndex a) (serial (slotIndex a) id) N S p
      rw [rankData, rankInput, slotIndex_order]
      rfl
    · refine ⟨fun j => ms (e j),?_,fun j => mem (e j)⟩
      simp [serial]
    · dsimp only [r]
  · intro t
    change (s - prefixWidth a) / 4 ≤ (jointHidden S u (mapOmissions cut U) t).card
    unfold jointHidden
    split
    · exact (side false (t.1,t.2.1)).trans (card_le_univ _)
    · rename_i ne
      exact joint _ _ t.2.1.property t.2.2.property ne t.1

end Front
