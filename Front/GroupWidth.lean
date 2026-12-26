import Front.BranchSize
import Front.SiblingData
import Front.ShuffleActs

namespace Front

variable {P X : Type} {m t k : ℕ} (x y z : P ≃ Fin k) (v : P → SubsetLabel)
  (S : Finset (Finset X)) (f : Finset X ≃ Fin m) (p : ↥S ≃ Fin t) (u : Finset X → SubsetLabel)
variable {n b d w1 w2 w3 : ℕ} {cs ds zs ranks : RowCode}

theorem localRows_size (hu : Function.Injective u) (hv : Function.Injective v)
    (hl : FitsRows n k w1 cs) (hr : FitsRows b k w2 ds) (hd : FitsRows d k w3 zs)
    (hw : RowWidth (6*m) ranks) :
    FitsRows (m*n + m*b + t*d) (k*t) (groupWidth m t k w1 w2 w3)
      (localRows x y z v S f p u n b d cs ds zs ranks) := by
  obtain ⟨nl, kl, wl⟩ := hl
  obtain ⟨nr, kr, wr⟩ := hr
  obtain ⟨nd, kd, wd⟩ := hd
  have inputs := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left m nl) (Nat.mul_le_mul_left m nr))
    (Nat.mul_le_mul_left t nd)
  have outputs : k*t ≤ m*w1 + m*w2 + t*w3 := by
    rw [Nat.mul_comm k t]
    exact (Nat.mul_le_mul_left t kd).trans (Nat.le_add_left _ _)
  have before := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left m kl) (Nat.mul_le_mul_left m kr))
    (Nat.mul_le_mul_left t kd)
  have after : k*(m+m+t) ≤ m*w1 + m*w2 + t*w3 := by
    rw [Nat.mul_comm k (m+m+t), Nat.add_mul, Nat.add_mul]
    exact before
  have branches := branchRows_width m t k b d wl wr wd kl kr nr nd
  have shuffle := shuffle_width (tableOrder f p x y z) (blockOrder x (tripleOrder f p))
    readBranch before after
  unfold localRows FitsRows groupWidth
  rw [shuffleRows_eq S f p x y z u v hu hv]
  exact ⟨inputs.trans (le_max_left _ _), outputs.trans (le_max_left _ _),
    ((branches.append shuffle).mono (le_max_left _ _)).append
      ((hw.repeated k).mono (le_max_right _ _))⟩

theorem localRows_length (n b d : ℕ) (cs ds zs ranks : RowCode) :
    (localRows x y z v S f p u n b d cs ds zs ranks).length =
      cs.length + ds.length + zs.length + 1 + ranks.length := by
  simp only [localRows, List.length_append, branchRows_length, shuffleRows, List.length_cons,
    List.length_nil, repeatRows_length]

end Front
