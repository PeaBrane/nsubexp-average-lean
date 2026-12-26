import Front.Recipe

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem recipe_width {W : ℕ} (r : Recipe)
    (h : (encSlot (runRecipe (0, r))).length ≤ 32 * (W + 2))
    (len : r.2.2.1.length ≤ W) (bits : ∀ s ∈ r.2.2.1, s.2.2 ≤ W) :
    (encRecipe r).length ≤ 128 * (W + 2) ^ 2 := by
  have source (s : BitSource) (hs : s ∈ r.2.2.1) : (encSource s).length ≤ W + 6 := by
    have bit (b : Bool) : (encBool b).length ≤ 1 := by cases b <;> decide
    rcases s with ⟨a, b, n⟩
    have left := bit a
    have right := bit b
    have pos : n ≤ W := bits _ hs
    simp only [encSource, Cslib.Encoding.length_encProd, Turing.MultiTapeTM.encUnary_apply,
      List.length_replicate]
    omega
  have packed : (encList encSource r.2.2.1).length ≤ W * (2 * (W + 6) + 1) :=
    (length_encList_le encSource r.2.2.1 (b := W + 6) source).trans
      (Nat.mul_le_mul_right _ len)
  calc
    _ ≤ (encSlot (runRecipe (0, r))).length + 2 * (encList encSource r.2.2.1).length := by
      rcases r with ⟨p, k, xs, u⟩
      simp only [encRecipe, encSlot, runRecipe, Cslib.Encoding.length_encProd]
      omega
    _ ≤ 32 * (W + 2) + 2 * (W * (2 * (W + 6) + 1)) :=
      Nat.add_le_add h (Nat.mul_le_mul_left 2 packed)
    _ ≤ 128 * (W + 2) ^ 2 := by nlinarith only [Nat.zero_le W, Nat.zero_le (W ^ 2)]

end Front
