import Front.Node
import Front.DecodeEquiv

namespace Front

variable {I P X E B : Type} (S : Finset (Finset E))
    (e : B × ↥S ≃ Points (I × Bool) P) (u : Finset E → X → Bool)

/-- The prefix uniquely determines the selector and hence the orientation of the suffix. -/
def groupedDecode :
    (B × ↥S) × Points I (X × Bool) ≃ Points (I × Bool) (P ⊕ X) :=
  let D (r : B × ↥S) := decodeEquiv I P X (u r.2.val)
  let base (w : Points (I × Bool) (P ⊕ X)) := e.symm (fun i t ↦ w i (.inl t))
  { toFun := fun t ↦ D t.1 (e t.1, t.2)
    invFun := fun w ↦ (base w, ((D (base w)).symm w).2)
    left_inv := by
      rintro ⟨r, z⟩
      let w := D r (e r, z)
      have hr : base w = r := e.symm_apply_apply r
      change (base w, ((D (base w)).symm w).2) = (r, z)
      rw [hr]
      simp only [w, Equiv.symm_apply_apply]
    right_inv := by
      intro w
      have hp : e (base w) = ((D (base w)).symm w).1 :=
        e.apply_symm_apply (fun i t ↦ w i (.inl t))
      change D (base w) (e (base w), ((D (base w)).symm w).2) = w
      rw [hp]
      exact (D (base w)).apply_symm_apply w }

theorem groupedDecode_apply (b : B) (C : ↥S) (z : Points I (X × Bool)) :
    groupedDecode S e u ((b, C), z) = decodePair (u C.val) (e (b, C)) z := rfl

end Front
