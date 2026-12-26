import Front.ChildLayout

namespace Front

variable {w u v : ℕ} {xs ys zs : RowCode}

theorem branchRows_length (m t k b d : ℕ) (left right diag : RowCode) :
    (branchRows m t k b d left right diag).length = left.length + right.length + diag.length := by
  simp only [branchRows, beside_length, repeatRows_length]

theorem branchRows_width (m t k b d : ℕ) (hl : RowWidth w xs) (hr : RowWidth u ys)
    (hd : RowWidth v zs) (kl : k ≤ w) (kr : k ≤ u) (bi : b ≤ u) (di : d ≤ v) :
    RowWidth (m*w + m*u + t*v) (branchRows m t k b d xs ys zs) := by
  have left := Nat.mul_le_mul_left m kl
  have sides := (hl.repeated m).beside (hr.repeated m) left (Nat.mul_le_mul_left m bi)
  exact sides.beside (hd.repeated t) (Nat.add_le_add left (Nat.mul_le_mul_left m kr))
    (Nat.mul_le_mul_left t di)

theorem shuffle_width {A B : Type} {n k : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin k) (q : B → A)
    {w : ℕ} (hn : n ≤ w) (hk : k ≤ w) : RowWidth w [indexLayer e f (fun b => carry (q b))] := by
  intro l hl
  rw [List.mem_singleton.mp hl]
  exact ⟨hn, (indexLayer_length e f (fun b => carry (q b))).le.trans hk,
    indexLayer_valid e f (fun b => carry (q b))⟩

end Front
