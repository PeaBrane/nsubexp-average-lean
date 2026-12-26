import Front.Layout

namespace Front

open SumsOfProducts

variable {p q K L : ℕ}

private def joinBits (h : q ≤ p) (a : (Fin (p - q) → 𝔽₂) × (Fin q → 𝔽₂)) (j : Fin p) : 𝔽₂ :=
  if hj : j.val < p - q then a.1 ⟨j.val, hj⟩ else a.2 ⟨j.val - (p - q), by omega⟩

/-- Split off the last `q` coordinates, leaving the prefix in its original order. -/
def splitBits (h : q ≤ p) : (Fin p → 𝔽₂) ≃ ((Fin (p - q) → 𝔽₂) × (Fin q → 𝔽₂)) where
  toFun z := (fun j ↦ z ⟨j.val, by omega⟩, fun j ↦ z ⟨p - q + j.val, by omega⟩)
  invFun := joinBits h
  left_inv z := by
    funext j
    by_cases hj : j.val < p - q
    · simp only [joinBits, dif_pos hj]
    · simp only [joinBits, dif_neg hj]
      refine congrArg z (Fin.ext ?_)
      exact Nat.add_sub_of_le (Nat.le_of_not_lt hj)
  right_inv a := by
    apply Prod.ext
    · funext j
      simp only [joinBits, dif_pos j.isLt]
    · funext j
      have hj : ¬ p - q + j.val < p - q := by omega
      simp only [joinBits, dif_neg hj]
      refine congrArg a.2 (Fin.ext ?_)
      change p - q + j.val - (p - q) = j.val
      omega

/-- Joining a common suffix preserves agreement outside any one prefix block. -/
theorem split_agree (h : q ≤ p) (u : Fin q → 𝔽₂) (i : Fin K) (x y : Fin (p - q) → 𝔽₂)
    (same : ∀ j ∈ (blocks (p - q) K L i)ᶜ, x j = y j) :
    ∀ j ∈ (blocks p K L i)ᶜ, (splitBits h).symm (x, u) j = (splitBits h).symm (y, u) j := by
  intro j hj
  change joinBits h (x, u) j = joinBits h (y, u) j
  by_cases small : j.val < p - q
  · simp only [joinBits, dif_pos small]
    exact same ⟨j.val, small⟩ hj
  · simp only [joinBits, dif_neg small]

end Front
