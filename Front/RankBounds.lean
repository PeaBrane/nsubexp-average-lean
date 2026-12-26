import Front.RankCircuit

namespace Front

private theorem rank_flatMap_bound {A B : Type} (ys : List A) (g : A → List B) (b : ℕ)
    (h : ∀ x ∈ ys, (g x).length ≤ b) : (ys.flatMap g).length ≤ ys.length * b := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (h a (by simp))

theorem rankPairs_length (l : ℕ) : (rankPairs l).length ≤ (l+1)^2 := by
  unfold rankPairs
  refine (rank_flatMap_bound _ _ (l+1) ?_).trans ?_
  · intro k hk
    rw [List.length_map, List.length_range]
    exact Nat.succ_le_of_lt (List.mem_range.mp hk)
  · simp [pow_two]

variable {X : Type} [DecidableEq X] {m : ℕ} (f : Finset X ≃ Fin m) (xs : List X)

theorem rankSequence_length :
    (rankSequence xs).length ≤ (xs.length+1)^2 * (2*xs.length+3) := by
  unfold rankSequence
  exact (rank_flatMap_bound _ (pairGates xs) _ (fun p _ => (pairGates_length xs p).le)).trans
    (Nat.mul_le_mul_right _ (rankPairs_length xs.length))

theorem rankRows_length : (rankRows f xs).length ≤ rankDepth xs.length := by
  simp only [rankRows, List.length_append, List.length_cons, List.length_nil, indexCode_length,
    rankDepth]
  have h := rankSequence_length xs
  omega

theorem rankRows_wired : Wired (6*m) (rankRows f xs) m := by
  let e := bankOrder f
  exact ((Wired.prepend e e resetRank (Wired.nil (6*m))).append
    (indexCode_wired e id (rankSequence xs))).append
      (Wired.prepend e f finishRank (Wired.nil m))

private theorem rankLayer_width {A B : Type} {n k : ℕ} (e : A ≃ Fin n) (d : B ≃ Fin k)
    (g : B → IndexedGate A) (h : k ≤ n) : RowWidth n [indexLayer e d g] := by
  intro l hl
  rw [List.mem_singleton.mp hl]
  exact ⟨le_rfl, (indexLayer_length e d g).le.trans h, indexLayer_valid e d g⟩

theorem rankRows_width : RowWidth (6*m) (rankRows f xs) := by
  let e := bankOrder f
  exact ((rankLayer_width e e resetRank le_rfl).append
    (indexCode_bound e id (rankSequence xs) le_rfl)).append
      (rankLayer_width e f finishRank (by omega))

end Front
