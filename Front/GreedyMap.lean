import Front.GreedyCover

namespace Front

variable {A B : Type} (f : A → B) (r : A → A → Bool) (s : B → B → Bool)

/-- The greedy scan commutes with a description of the candidates that
preserves every comparison, even if it loses other information. -/
theorem eraseDups_map (eq : ∀ x y, s (f x) (f y) = r x y) (xs : List A) :
    (xs.map f).eraseDupsBy s = (xs.eraseDupsBy r).map f := by
  let step {C : Type} (p : C → C → Bool) (kept : List C) (x : C) :=
    if kept.any (p x) then kept else kept ++ [x]
  have run (ys zs : List A) :
      (ys.map f).foldl (step s) (zs.map f) = (ys.foldl (step r) zs).map f := by
    induction ys generalizing zs with
    | nil => rfl
    | cons y ys ih =>
      have test : (zs.map f).any (s (f y)) = zs.any (r y) := by
        simp only [List.any_map, Function.comp_def, eq]
      have head : step s (zs.map f) (f y) = (step r zs y).map f := by
        unfold step
        rw [test]
        split <;> simp
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, head, ih]
  rw [List.eraseDupsBy_eq_foldl, List.eraseDupsBy_eq_foldl]
  exact run xs []

end Front
