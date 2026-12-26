import Front.Butterfly

namespace Front

open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

private theorem layers_keep_zero (l : List X) (f : Finset X → R) (i : X) (hn : i ∉ l)
    (zero : ∀ T, i ∈ T → f T = 0) (U : Finset X) (mem : i ∈ U) :
    runLayers (-1 : R) l f U = 0 := by
  induction l generalizing f with
  | nil => exact zero U mem
  | cons j l ih =>
    have ne : i ≠ j := fun h ↦ hn (List.mem_cons.mpr (.inl h))
    have tail : i ∉ l := fun h ↦ hn (List.mem_cons.mpr (.inr h))
    change runLayers (-1 : R) l (layer (-1) j f) U = 0
    refine ih _ tail ?_
    intro T hi
    have he : i ∈ T.erase j := mem_erase.mpr ⟨ne, hi⟩
    simp [layer, zero T hi, zero (T.erase j) he]

/-- Taking the difference in an ignored coordinate kills every entry containing it.
The remaining layers avoid that coordinate by nodup. -/
theorem omitted_zero (l : List X) (f : Finset X → R) (i : X) (hl : l.Nodup) (hi : i ∈ l)
    (ign : ∀ T, f T = f (T.erase i)) (U : Finset X) (mem : i ∈ U) :
    runLayers (-1 : R) l f U = 0 := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hl
    change runLayers (-1 : R) l (layer (-1) j f) U = 0
    by_cases eq : i = j
    · subst j
      refine layers_keep_zero l _ i fresh ?_ U mem
      intro T ht
      rw [layer, if_pos ht, ign T, neg_one_mul, add_neg_cancel]
    · refine ih _ rest ((List.mem_cons.mp hi).resolve_left eq) ?_
      intro T
      have hm : j ∈ T.erase i ↔ j ∈ T := by simp [Ne.symm eq]
      simp only [layer, hm]
      rw [ign T, ign (T.erase j), erase_right_comm (s := T) (a := j) (b := i)]

/-- A repeated coordinate violates the support conclusion, even for a constant. -/
theorem repeated_layer :
    runLayers (-1 : ℤ) [true, true] (fun _ => 1) {true} = -1 := by
  norm_num [runLayers, layer]

end Front
