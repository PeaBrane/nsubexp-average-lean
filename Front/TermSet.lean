import Front.LeafTable
import Front.SerialGate

namespace Front

open Finset

private theorem serial_mem_iff {A B : Type} {n : ℕ} (e : A ≃ Fin n) (g : A → B) (b : B) :
    b ∈ serial e g ↔ ∃ a, g a = b := by
  rw [serial_keys e g]
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact List.mem_map_of_mem (f := g) (serial_onto e a)

private theorem table_nodup (om : List TermLabel) (outs : List SubsetLabel)
    (terms : (om.map Prod.fst).Nodup) (sets : outs.Nodup) : (termTable om outs).Nodup := by
  induction om with
  | nil => simp [termTable]
  | cons a om ih =>
    rw [List.map_cons] at terms
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp terms
    change (((outs.filter (visiblePair a)).map fun s ↦ (a.1, s)) ++ termTable om outs).Nodup
    refine List.nodup_append.mpr ⟨?_, ih rest, ?_⟩
    · exact (List.Nodup.filter (visiblePair a) sets).map (fun _ _ eq ↦ congrArg Prod.snd eq)
    · intro y hy z hz h
      subst z
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
      obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hz
      obtain ⟨t, _, eq⟩ := List.mem_map.mp hs
      have same := congrArg Prod.fst eq
      exact fresh (List.mem_map.mpr ⟨b, hb, same⟩)

variable {X J : Type} [Fintype X] [DecidableEq X] (U : J → Finset X)
  (coord : X → ℕ) (xs : List X) (term : J → ℕ) {k m : ℕ}
  (ej : J ≃ Fin k) (f : Finset X ≃ Fin m)

def omList : List TermLabel := serial ej (fun j ↦ (term j, labelSet coord xs (U j)))

def termList : List TermLabel :=
  termTable (omList U coord xs term ej) (serial f (labelSet coord xs))

theorem termList_nodup (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs)
    (hj : Function.Injective term) : (termList U coord xs term ej f).Nodup := by
  have eq : (omList U coord xs term ej).map Prod.fst = serial ej term := by
    simp only [omList, serial, List.map_ofFn, Function.comp_def]
  unfold termList
  apply table_nodup
  · rw [eq]
    exact serial_nodup ej term hj
  · exact serial_nodup f _ (labelSet_injective coord xs hc cover)

private theorem visible_label (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs)
    (j : J) (s : Finset X) :
    visiblePair (term j, labelSet coord xs (U j)) (labelSet coord xs s) = true ↔
      s ∈ (univ \ U j).powerset := by
  rw [mem_powerset, subset_univ_sdiff_iff]
  let hit := (labelSet coord xs s).any fun n ↦ decide (n ∈ labelSet coord xs (U j))
  change (!hit) = true ↔ Disjoint s (U j)
  constructor
  · intro hv
    apply Finset.disjoint_left.mpr
    intro i hi hu
    have hh : hit = true := List.any_eq_true.mpr
      ⟨coord i, (mem_labelSet coord xs hc cover i s).mpr hi,
        by simp only [decide_eq_true_eq]; exact (mem_labelSet coord xs hc cover i (U j)).mpr hu⟩
    simp [hh] at hv
  · intro hd
    cases hh : hit with
    | false => rfl
    | true =>
      obtain ⟨n, hn, hu⟩ := List.any_eq_true.mp hh
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      have hs : i ∈ s := of_decide_eq_true (List.mem_filter.mp hi).2
      have hm := (mem_labelSet coord xs hc cover i (U j)).mp (of_decide_eq_true hu)
      exact (Finset.disjoint_left.mp hd hs hm).elim

/-- The table enumerates precisely the labels of subsets avoiding their summand's omissions. -/
theorem termList_mem (hc : Function.Injective coord) (cover : ∀ x, x ∈ xs) (y : TermLabel) :
    y ∈ termList U coord xs term ej f ↔ ∃ a : LeafIndex U, labelTerm U coord xs term a = y := by
  unfold termList termTable omList
  constructor
  · intro hy
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp hy
    obtain ⟨j, rfl⟩ := (serial_mem_iff _ _ _).mp ha
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp hrow
    obtain ⟨hset, hv⟩ := List.mem_filter.mp hs
    obtain ⟨t, rfl⟩ := (serial_mem_iff _ _ _).mp hset
    exact ⟨⟨j, t, (visible_label U coord xs term hc cover j t).mp hv⟩, eq⟩
  · rintro ⟨⟨j, t, ht⟩, rfl⟩
    refine List.mem_flatMap.mpr ⟨(term j, labelSet coord xs (U j)), ?_, ?_⟩
    · exact (serial_mem_iff _ _ _).mpr ⟨j, rfl⟩
    · refine List.mem_map.mpr ⟨labelSet coord xs t, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (serial_mem_iff _ _ _).mpr ⟨t, rfl⟩
      · exact (visible_label U coord xs term hc cover j t).mpr ht

end Front
