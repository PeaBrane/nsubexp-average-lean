import Front.Layout

namespace Front

open SumsOfProducts

variable {p K L : ℕ}

private def wordIndex (h : K * L ≤ p) : (Fin K × Fin L) ⊕ Fin (p - K * L) ≃ Fin p :=
  let e := Nat.add_sub_of_le h
  let resize : Fin (K * L + (p - K * L)) ≃ Fin p :=
    ⟨Fin.cast e, Fin.cast e.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin (p - K * L)))).trans
    (finSumFinEquiv.trans resize)

/-- Read the first `K * L` bits as consecutive length-`L` words, retaining the suffix. -/
def wordEquiv (h : K * L ≤ p) :
    (Fin p → 𝔽₂) ≃ ((Fin K → Fin L → 𝔽₂) × (Fin (p - K * L) → 𝔽₂)) where
  toFun z := (fun i j ↦ z (wordIndex h (.inl (i, j))), fun k ↦ z (wordIndex h (.inr k)))
  invFun a j := Sum.elim (fun t : Fin K × Fin L ↦ a.1 t.1 t.2) a.2 ((wordIndex h).symm j)
  left_inv z := by
    funext j
    obtain ⟨t, rfl⟩ := (wordIndex h).surjective j
    cases t <;> simp
  right_inv a := by
    apply Prod.ext
    · funext i j
      simp
    · funext k
      simp

/-- Changing one word can only affect coordinates of its own block. -/
theorem word_agree (h : K * L ≤ p) (u : Fin (p - K * L) → 𝔽₂) (i : Fin K)
    (x y : Fin K → Fin L → 𝔽₂) (same : ∀ j, j ≠ i → x j = y j) :
    ∀ j ∈ (blocks p K L i)ᶜ, (wordEquiv h).symm (x, u) j = (wordEquiv h).symm (y, u) j := by
  intro j hj
  obtain ⟨t, rfl⟩ := (wordIndex h).surjective j
  rcases t with ⟨a, b⟩ | k
  · have ha : a ≠ i := by
      intro hai
      apply hj
      rw [hai]
      change i.val * L ≤ b.val + L * i.val ∧ b.val + L * i.val < i.val * L + L
      rw [Nat.mul_comm L i.val]
      omega
    simpa [wordEquiv] using congrFun (same a ha) b
  · simp [wordEquiv]

end Front
