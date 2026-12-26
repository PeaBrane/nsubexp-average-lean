import Front.Stride

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem signed_width (s : SignedBit) : (encPairBit s).length = 4 := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem prodSteps_cellMax (is : List ℕ) (xs : List SignedCell) :
    listMax (fun x ↦ (encCell x).length) (is.foldl prodStep xs) ≤
      listMax (fun x ↦ (encCell x).length) xs := by
  apply listMax_le
  rintro ⟨n, s⟩ hx
  have hn : n ∈ xs.map Prod.fst := by
    rw [← prodSteps_fst is xs]
    exact List.mem_map_of_mem (f := Prod.fst) hx
  obtain ⟨⟨m, t⟩, ht, he⟩ := List.mem_map.mp hn
  change m = n at he
  subst m
  have eq : (encCell (n, s)).length = (encCell (n, t)).length := by
    simp only [encCell, Cslib.Encoding.length_encProd, signed_width]
  exact eq.le.trans (le_listMax (f := fun x ↦ (encCell x).length) ht)

theorem prodSteps_size (is : List ℕ) (xs : List SignedCell) :
    (encList encCell (is.foldl prodStep xs)).length = (encList encCell xs).length := by
  have width (x : SignedCell) : (encCell x).length = 2 * (encNat x.1).length + 1 + 4 := by
    rcases x with ⟨n, s⟩
    simp only [encCell, Cslib.Encoding.length_encProd, signed_width]
  have widths := congrArg (List.map (fun n ↦ 2 * (encNat n).length + 1 + 4))
    (prodSteps_fst is xs)
  simp only [List.map_map, Function.comp_def] at widths
  simp only [Cslib.Encoding.length_encList, List.map_map, Function.comp_def, width,
    widths, prodSteps_length]

end Front
