import Front.Traversal

namespace Front.Traversal

theorem steps_bound (d : ℕ) : steps d ≤ 2 * (2^d)^2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    have pos : 1 ≤ (2^d)^2 := Nat.one_le_pow _ _ (Nat.two_pow_pos d)
    rw [steps, pow_succ (2 : ℕ) d, mul_pow, show (2 : ℕ)^2 = 4 by decide]
    omega

variable {A : Type} {t : Traversal A} {v : A ↪ List Bool} {ids : List ℕ}
  {limit d : ℕ} {z : NodeInput}

theorem within_enter (ok : t.Within v ids limit d z) :
    (encVisit ((false,d),z)).length ≤ limit := by
  cases d <;> rw [Within] at ok <;> exact ok.1

private theorem iterate_first {B : Type} (f : B → B) (m n : ℕ) (x : B) :
    f^[m+n] x = f^[n] (f^[m] x) := by
  rw [Nat.add_comm m n, Function.iterate_add_apply]

theorem visit_run [Inhabited A] (ok : t.Within v ids limit d z) (cs : List Visit) (xs : List A) :
    (t.step v ids limit)^[steps d] (((false,d),z)::cs,xs) = (cs,t.eval ids d z :: xs) := by
  revert cs xs
  induction d generalizing z with
  | zero =>
    intro cs xs
    rw [Within] at ok
    change (cs, pushIfFits v limit (t.eval ids 0 z) xs) = _
    rw [pushIfFits, if_pos ok.2]
  | succ d ih =>
    intro cs xs
    rw [Within] at ok
    obtain ⟨_, closeFits, resultFits, left, right, diag⟩ := ok
    let w := splitNode (z,ids)
    have entered : (t.step v ids limit)^[1] (((false,d+1),z)::cs,xs) =
        (((false,d),w.2.1) :: ((false,d),w.2.2.1) :: ((false,d),w.2.2.2) ::
          ((true,d),z) :: cs, xs) := by
      change (enter ids limit d z cs, xs) = _
      simp only [enter, w, pushIfFits, if_pos closeFits, if_pos (within_enter left),
        if_pos (within_enter right), if_pos (within_enter diag)]
    rw [steps, iterate_first, entered, iterate_first, ih (z := w.2.1) left,
      iterate_first, ih (z := w.2.2.1) right, iterate_first, ih (z := w.2.2.2) diag]
    change (cs, pushIfFits v limit (t.eval ids (d+1) z) xs) = _
    rw [pushIfFits, if_pos resultFits]

end Front.Traversal
