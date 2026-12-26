import Front.RawTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

variable {α β γ : Type} {a : α ↪ List Bool} {b : β ↪ List Bool} {c : γ ↪ List Bool}

/-- A computed index into a fixed finite collection of polynomial-time maps. -/
theorem finiteMap_time [Fintype β] [DecidableEq β] [Nonempty β] {g : α → β}
    (hg : ComputableInPolyTime g a b) (f : β → α → γ)
    (hf : ∀ i, ComputableInPolyTime (f i) a c) :
    ComputableInPolyTime (fun x => f (g x) x) a c := by
  obtain ⟨d⟩ := ‹Nonempty β›
  have restrict (S : Finset β) :
      ComputableInPolyTime (fun x => if g x ∈ S then f (g x) x else f d x) a c := by
    induction S using Finset.induction_on with
    | empty => simpa using hf d
    | @insert i S _ ih =>
      have sel : ComputableInPolyTime (fun j => decide (j = i)) b encBool := of_finite _
      have step := ComputableInPolyTime.ite (sel.comp hg) (hf i) ih
      have eq : (fun x => if g x ∈ insert i S then f (g x) x else f d x) =
          (fun x => if decide (g x = i) then f i x
                    else if g x ∈ S then f (g x) x else f d x) := by
        funext x
        by_cases h : g x = i <;> simp [h]
      rw [eq]
      exact step
  simpa using restrict Finset.univ

end Front
