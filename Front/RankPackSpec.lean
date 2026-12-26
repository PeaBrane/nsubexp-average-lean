import Front.RankPacked

namespace Front

variable {X : Type} [DecidableEq X] {l t : ℕ} (c : X ≃ Fin l) (xs : List X) (N : ℕ)
    (S : Finset (Finset X)) (p : ↥S ≃ Fin t)

def rankData : RankData :=
  (rankInput c xs N, serial p (fun s => labelSet (fun i => (c i).val) xs s.val))

/-- Only the two full tables and the correction table are inputs. The output
retains exactly the selectors, in the same order as the correction table. -/
theorem packRanks_spec (len : xs.length = l) (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (big : 2 ^ l ≤ N) (small : t ≤ 2 ^ l) :
    let z := rankData c xs N S p
    let cs := packRanks z
    let m := 2 ^ l
    ∃ f : Finset X ≃ Fin m,
      subsetTable z.1.1 z.1.2 = serial f (labelSet (fun i => (c i).val) xs) ∧
      cs.length ≤ rankDepth l + 2 ∧ RowWidth (6*m) cs ∧ Wired (m+m+t) cs t ∧
      ∀ (R : Type) [CommRing R] (v : ℕ → R) (s : ↥S),
        evalRow cs v (p s).val =
          downRank xs (fun a => tripleRead S f p v (.inl (.inl a)))
            (fun a => tripleRead S f p v (.inl (.inr a))) s.val.card s.val -
          tripleRead S f p v (.inr s) := by
  obtain ⟨f,tab,depth,width,wired,eval⟩ := buildRanks_spec c xs N len nd cover big
  have inj : Function.Injective (fun i => (c i).val) := fun _ _ h => c.injective (Fin.ext h)
  have hu := labelSet_injective _ xs inj cover
  have eq := packRanks_eq S f p (rankInput c xs N) _ hu tab
  refine ⟨f,tab,?_⟩
  dsimp only [rankData]
  rw [eq]
  refine ⟨?_, packed_width S f p width small, packed_wired S f p wired, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro R _ v s
    exact packed_eval S f p v xs _ s (fun y => eval R y s.val)

end Front
