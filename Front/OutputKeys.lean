import Front.OutputData
import Front.LiftSpec

namespace Front
open SumsOfProducts

private def packThree {A B : Type} {r q s : ℕ} (f : A ≃ Fin (2^r)) (g : B ≃ Fin (2^q))
    (size : r+q+q = s) : A × B × B ≃ Fin (2^s) :=
  let assoc : A × B × B ≃ (A × B) × B :=
    ⟨fun x => ((x.1,x.2.1),x.2.2), fun y => (y.1.1,y.1.2,y.2), fun _ => rfl, fun _ => rfl⟩
  (assoc.trans (blockOrder (blockOrder f g) g)).trans
    (finCongr (by rw [← pow_add, ← pow_add, size]))

private theorem unpackThree {A B : Type} {r q s : ℕ} (f : A ≃ Fin (2^r)) (g : B ≃ Fin (2^q))
    (size : r+q+q = s) (x : A × B × B) :
    let j := (packThree f g size x).val
    ((j >>> q) >>> q) = (f x.1).val ∧
      (j >>> q) % 2^q = (g x.2.1).val ∧ j % 2^q = (g x.2.2).val := by
  intro j
  have outer := unpackOrder (blockOrder f g) g ((x.1,x.2.1),x.2.2)
  have inner := unpackOrder f g (x.1,x.2.1)
  have hi : j >>> q = (blockOrder f g (x.1,x.2.1)).val := outer.1
  rw [hi]
  exact ⟨inner.1, inner.2, outer.2⟩

private theorem keyWidth_eq (p : ℕ) :
    2 + extraWidth p + extraWidth p = keyWidthBits p :=
  Nat.add_assoc _ _ _

private def keyOrder (p : ℕ) : RowKey p ≃ Fin (2^keyWidthBits p) :=
  packThree (r := 2) (q := extraWidth p)
    (Equiv.refl (Fin 4)) (Equiv.refl (Fin (2^extraWidth p))) (keyWidth_eq p)

private theorem fourCode_val (i : Fin 4) : fourCode i.val = i := by
  fin_cases i <;> rfl

private theorem outputKey_eq {p : ℕ} (x : RowKey p) :
    outputKey p (keyOrder p x).val = numberKey x := by
  obtain ⟨high, mid, low⟩ := unpackThree (r := 2) (q := extraWidth p)
    (Equiv.refl (Fin 4)) (Equiv.refl (Fin (2^extraWidth p))) (keyWidth_eq p) x
  dsimp only [outputKey, keyOrder]
  erw [high, mid, low]
  simp only [Equiv.refl_apply, fourCode_val, numberKey]

private def bitsOrder (n : ℕ) : (Fin n → 𝔽₂) ≃ Fin (2^n) :=
  let read (m : Fin (2^n)) (i : Fin n) : 𝔽₂ := if m.val.testBit i.val then 1 else 0
  have recover (z : Fin n → 𝔽₂) : read (bitNumber z) = z := by
    funext i
    simp only [read, bitNumber_testBit]
    rcases bit_cases (z i) with h | h <;> simp [h]
  { toFun := bitNumber
    invFun := read
    left_inv := recover
    right_inv := by
      intro m
      obtain ⟨z, rfl⟩ := (bitNumber_bijective n).2 m
      exact congrArg bitNumber (recover z) }

private theorem packedWidth (p : ℕ) :
    extraWidth p + keyWidthBits p + keyWidthBits p = termWidth (blockCount p) := by
  unfold keyWidthBits termWidth extraWidth
  omega

def outputTermOrder (p : ℕ) : TermOrder p :=
  packThree (bitsOrder (extraWidth p)) (keyOrder p) (packedWidth p)

theorem outputKeys_eq {p : ℕ} (t : ChunkTerm (blockCount p)) :
    outputKeys p (outputTermOrder p t).val = (numberKey t.2.1,numberKey t.2.2) := by
  obtain ⟨_, mid, low⟩ := unpackThree (bitsOrder (extraWidth p)) (keyOrder p) (packedWidth p) t
  dsimp only [outputKeys, outputTermOrder]
  erw [mid, low, outputKey_eq, outputKey_eq]

theorem outputBits_eq {p : ℕ} (t : ChunkTerm (blockCount p)) :
    outputBits p (outputTermOrder p t).val = boolsOf t.1 := by
  obtain ⟨high, _⟩ := unpackThree (bitsOrder (extraWidth p)) (keyOrder p) (packedWidth p) t
  dsimp only [outputBits, outputTermOrder, boolsOf]
  erw [high]
  apply ofFn_map_range
  intro i
  exact bitNumber_testBit t.1 i

end Front
