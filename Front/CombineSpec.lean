import Front.CombineRows

namespace Front

variable {I X J : Type} {d a l rows t : ℕ} (r : Routing I X J d a l)
    (e : GroupIndex d a × Routing.ChildPoints d l ≃ Fin rows)
    (p : ↥r.sels ≃ Fin t) (c : Slots a ≃ Fin (prefixWidth a + 1)) (N : ℕ)

/-- Run one rank calculation for each outer group and each child point.
The three input tables are interleaved by group and child point. -/
theorem Routing.combine_spec (big : 2 ^ (prefixWidth a + 1) ≤ N) :
    let data := rankData c r.order N r.sels p
    let cs := combineRows (rows, data)
    let size := Nat.card (Points I X)
    ∃ f : Finset (Slots a) ≃ Fin (2 ^ (prefixWidth a + 1)),
      subsetTable data.1.1 data.1.2 = serial f (labelSet (fun i => (c i).val) r.order) ∧
      cs.length ≤ rankDepth (prefixWidth a + 1) + 2 ∧
      RowWidth (12*size) cs ∧ Wired (5*size) cs size ∧
      ∀ (R : Type) [CommRing R] (v : ℕ → R) (x : Points I X),
        evalRow cs v (r.combineOrder e p x).val = r.mergeTables e p f v x := by
  have small : t ≤ 2 ^ (prefixWidth a + 1) := by
    have ht := Fintype.card_congr p.symm
    rw [Fintype.card_fin, r.selCount] at ht
    rw [ht, pow_succ]
    omega
  obtain ⟨f, tab, depth, width, wired, eval⟩ :=
    packRanks_spec c r.order N r.sels p r.order_length r.once r.cover big small
  have w := wired.repeated rows
  have bound := width.repeated rows
  rw [r.rank_width e] at bound
  rw [r.combine_input e p, r.combine_count e p] at w
  refine ⟨f, tab, ?_, bound, w, ?_⟩
  · simpa only [combineRows, repeatRows_length] using depth
  · intro R _ v x
    exact r.combine_eval e p f _ wired (eval R) v x

end Front
