import Front.RankProgramTime
import Front.RankSerial
import Front.RankCorrect
import Front.RankBounds

namespace Front

variable {X : Type} [DecidableEq X] {l : ℕ} (c : X ≃ Fin l) (xs : List X) (N : ℕ)

def rankInput := (xs.map (fun i => (c i).val), List.range N)

/-- The generated labels fix the subset order used on all six input banks
and on the output. Only the three data banks affect the result. -/
theorem buildRanks_spec (len : xs.length = l) (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (big : 2 ^ l ≤ N) :
    let data := rankInput c xs N
    let cs := buildRanks data
    ∃ f : Finset X ≃ Fin (2 ^ l),
      subsetTable data.1 data.2 = serial f (labelSet (fun i => (c i).val) xs) ∧
      cs.length ≤ rankDepth l ∧ RowWidth (6 * 2 ^ l) cs ∧ Wired (6 * 2 ^ l) cs (2 ^ l) ∧
      ∀ (R : Type) [CommRing R] (z : ℕ → R) (s : Finset X),
        evalRow cs z (f s).val =
          downRank xs (rankRead f z 0) (rankRead f z 1) s.card s - rankRead f z 2 s := by
  obtain ⟨f,outs⟩ := subsetTable_serial c xs len N big
  have inj : Function.Injective (fun i => (c i).val) := fun _ _ h => c.injective (Fin.ext h)
  have eq : buildRanks (rankInput c xs N) = rankRows f xs := by
    simp only [buildRanks, rankInput, outs]
    exact rankProgram_eq f _ xs inj nd cover
  refine ⟨f,outs,?_⟩
  rw [eq]
  refine ⟨by simpa only [len] using rankRows_length f xs, rankRows_width f xs, rankRows_wired f xs, ?_⟩
  intro R _ z s
  apply rankRows_eval
  have sub : s ⊆ xs.toFinset := fun i _ => List.mem_toFinset.mpr (cover i)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_of_nodup nd).le

end Front
