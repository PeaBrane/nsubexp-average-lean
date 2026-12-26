import Front.PatternOrder
import Front.RecipeWidth
import Front.StreamTime

namespace Front
open Cslib Cslib.Circuits Turing.MultiTapeTM

variable {p n : ℕ} {tree : CoreSchedule p} {C : Circuit Boolean.signature p 1}

theorem recipeEntry_width (h : Fits p) (off : ℕ) (w : List Bool) (q : PatternPos tree C) :
    (encRecipe (recipeEntry h C tree q)).length ≤ 128 * (tableWidth (tableInput C off w) + 2)^2 := by
  have small : p ≤ tableWidth (tableInput C off w) := tableWidth_ge (tableInput C off w)
  obtain ⟨len, bits⟩ := recipeEntry_bits h C tree q
  refine recipe_width _ ?_ (len.trans small) (fun s hs => (bits s hs).trans small)
  let u := (freeNumber p).symm ⟨0, Nat.two_pow_pos _⟩
  have step := run_recipeEntry h C u tree q
  have first : (freeNumber p u).val = 0 := by simp [u]
  rw [first] at step
  rw [step]
  exact Layout.entry_width h off w (tree := tree) (C := C) (q.1,u,q.2)

/-- Empty plans are permitted outside the valid-input specification. -/
inductive FitsPlan : Metadata → Plan → Prop where
  | empty (m : Metadata) : FitsPlan m (0,[])
  | ofOrder {p n : ℕ} (h : Fits p) {C : Circuit Boolean.signature p 1}
      (off : ℕ) {tree : CoreSchedule p} (ord : PatternPos tree C ≃ Fin n) :
      FitsPlan ((p,off),C.code) (plan ord h)

theorem FitsPlan.stream {m : Metadata} {a : Plan} (ha : FitsPlan m a) (w : List Bool) :
    IsStream (m,w) (expandPlan m.1.1 a) := by
  cases ha with
  | empty => exact IsStream.empty _
  | ofOrder h off ord =>
    rw [expand_plan]
    exact IsStream.ofLayout h (orderedLayout ord) off w

theorem FitsPlan.short {m : Metadata} {a : Plan} (ha : FitsPlan m a) (w : List Bool) :
    ∀ r ∈ a.2, (encRecipe r).length ≤ 128 * (tableWidth (m,w) + 2)^2 := by
  cases ha with
  | empty => simp
  | ofOrder h off ord =>
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact recipeEntry_width h off w (ord.symm i)

variable {make : Metadata → Plan} (shape : ∀ m, FitsPlan m (make m))
include shape

theorem plan_stream (v : TableInput) : IsStream v (expandPlan v.1.1.1 (make v.1)) :=
  (shape v.1).stream v.2

theorem plan_count :
    Bounded tableWidth tableVolume (fun v => (make v.1).1) := by
  have clock := stream_bound (xs := fun v => expandPlan v.1.1.1 (make v.1)) (plan_stream shape)
  simpa only [expandPlan, List.length_map, List.length_range] using clock

theorem plan_narrow :
    Narrow tableWidth (fun v => listMax (fun r => (encRecipe r).length) (make v.1).2) := by
  have base : Narrow tableWidth (fun v => tableWidth v + 2) := ⟨1, fun _ => by rw [pow_one]⟩
  refine ((Narrow.const tableWidth 128).mul (base.pow 2)).mono fun v => ?_
  exact listMax_le ((shape v.1).short v.2)

end Front
