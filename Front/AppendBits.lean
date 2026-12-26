import Front.Views
import Front.RowRank

namespace Front
open SumsOfProducts

def boolsOf {p : ℕ} (z : Fin p → 𝔽₂) := List.ofFn (toBool z)

@[simp] theorem length_boolsOf {p : ℕ} (z : Fin p → 𝔽₂) : (boolsOf z).length = p :=
  List.length_ofFn

@[simp] theorem getElem?_boolsOf {p : ℕ} (z : Fin p → 𝔽₂) {i : ℕ} (hi : i < p) :
    (boolsOf z)[i]? = some (toBool z ⟨i, hi⟩) := by
  have h : i < (boolsOf z).length := by simpa only [length_boolsOf] using hi
  rw [List.getElem?_eq_getElem h]
  simp only [boolsOf, List.getElem_ofFn]

/-- The coordinate split stores the suffix immediately after the prefix. -/
theorem boolsOf_split {p q : ℕ} (h : q ≤ p) (x : Fin (p - q) → 𝔽₂) (u : Fin q → 𝔽₂) :
    boolsOf ((splitBits h).symm (x, u)) = boolsOf x ++ boolsOf u := by
  have parts (z : Fin p → 𝔽₂) :
      boolsOf z = boolsOf (splitBits h z).1 ++ boolsOf (splitBits h z).2 := by
    let a : Fin (p - q) → Bool := fun t ↦ toBool z ⟨t.val, by omega⟩
    let b : Fin q → Bool := fun t ↦ toBool z ⟨p - q + t.val, by omega⟩
    change List.ofFn (toBool z) = List.ofFn a ++ List.ofFn b
    have ha : (List.ofFn a).length = p - q := List.length_ofFn
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, Nat.sub_add_cancel h]
    · intro i _ _
      by_cases hi : i < (List.ofFn a).length
      · rw [List.getElem_append_left hi]
        simp only [List.getElem_ofFn, a]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
        simp only [List.getElem_ofFn, b]
        apply congrArg (toBool z)
        apply Fin.ext
        change i = p - q + (i - (List.ofFn a).length)
        omega
  simpa only [Equiv.apply_symm_apply] using parts ((splitBits h).symm (x, u))

end Front
