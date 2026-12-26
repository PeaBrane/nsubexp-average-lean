import Front.Node

namespace Front

private def decodeSide (b v : Bool) : Bool := if b then !v else v

private theorem decode_side_twice (b v : Bool) : decodeSide (decodeSide b v) v = b := by
  cases b <;> cases v <;> rfl

/-- Each orientation permutes the two copies of a suffix coordinate and fixes the prefixes. -/
def decodeEquiv (I P X : Type) (u : X → Bool) :
    Points (I × Bool) P × Points I (X × Bool) ≃ Points (I × Bool) (P ⊕ X) where
  toFun t := decodePair u t.1 t.2
  invFun w := (fun i e ↦ w i (.inl e), fun i t ↦ w (i, decodeSide t.2 (u t.1)) (.inr t.1))
  left_inv t := by
    apply Prod.ext
    · rfl
    · funext i a
      obtain ⟨e, b⟩ := a
      change t.2 i (e, decodeSide (decodeSide b (u e)) (u e)) = t.2 i (e, b)
      rw [decode_side_twice]
  right_inv w := by
    funext a t
    obtain ⟨i, b⟩ := a
    rcases t with e | e
    · rfl
    · change w (i, decodeSide (decodeSide b (u e)) (u e)) (.inr e) = w (i, b) (.inr e)
      rw [decode_side_twice]

theorem decodeEquiv_apply {I P X : Type} (u : X → Bool) (p : Points (I × Bool) P)
    (z : Points I (X × Bool)) : decodeEquiv I P X u (p, z) = decodePair u p z := rfl

end Front
