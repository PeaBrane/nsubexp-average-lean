import Front.CoreTemplate
import Front.IndexBits

namespace Front
open SumsOfProducts

abbrev FreeIndex (p : ℕ) :=
  (Fin (blockCount p) × Fin (wordLen p - coreLen p)) ⊕ Fin (shaved p - blockCount p * wordLen p)

def freeBits (p : ℕ) :=
  blockCount p * (wordLen p - coreLen p) + (shaved p - blockCount p * wordLen p)

def freeSerial (p : ℕ) : FreeIndex p ≃ Fin (freeBits p) :=
  (Equiv.sumCongr finProdFinEquiv
    (Equiv.refl (Fin (shaved p - blockCount p * wordLen p)))).trans finSumFinEquiv

def freePoint {p : ℕ} (u : Fixing p) : FreeIndex p → 𝔽₂ :=
  Sum.elim (fun a ↦ u.2 a.1 a.2) u.1

/-- The low bits enumerate the rest of each word, followed by the extra coordinates. -/
def freeNumber (p : ℕ) : Fixing p ≃ Fin (2 ^ freeBits p) :=
  let flatten : Fixing p ≃ (Fin (freeBits p) → 𝔽₂) :=
    { toFun := fun u i ↦ freePoint u ((freeSerial p).symm i)
      invFun := fun z ↦
        (fun t ↦ z (freeSerial p (.inr t)), fun i j ↦ z (freeSerial p (.inl (i, j))))
      left_inv := by
        intro u
        apply Prod.ext
        · funext t
          simp [freePoint]
        · funext i j
          simp [freePoint]
      right_inv := by
        intro z
        funext i
        obtain ⟨t, rfl⟩ := (freeSerial p).surjective i
        cases t <;> simp [freePoint] }
  let read : Fin (2 ^ freeBits p) → Fin (freeBits p) → 𝔽₂ :=
    fun m i ↦ if m.val.testBit i.val then 1 else 0
  have recover (z : Fin (freeBits p) → 𝔽₂) : read (bitNumber z) = z := by
    funext i
    simp only [read, bitNumber_testBit]
    rcases bit_cases (z i) with h | h <;> simp [h]
  flatten.trans
    { toFun := bitNumber
      invFun := read
      left_inv := recover
      right_inv := by
        intro m
        obtain ⟨z, rfl⟩ := (bitNumber_bijective (freeBits p)).2 m
        exact congrArg bitNumber (recover z) }

theorem freeNumber_testBit {p : ℕ} (u : Fixing p) (t : FreeIndex p) :
    (freeNumber p u).val.testBit (freeSerial p t).val = decide (freePoint u t = 1) := by
  change (bitNumber (fun i ↦ freePoint u ((freeSerial p).symm i))).val.testBit
    (freeSerial p t).val = _
  rw [bitNumber_testBit, Equiv.symm_apply_apply]

theorem freeBits_le {p : ℕ} (h : Fits p) : freeBits p ≤ p := by
  calc
    freeBits p ≤ blockCount p * wordLen p + (shaved p - blockCount p * wordLen p) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    _ = shaved p := Nat.add_sub_of_le h.words
    _ ≤ p := Nat.sub_le p _

end Front
