import Blocks.Tables

namespace SumsOfProducts

/-- The protocol still works when the type fields are fixed and then removed from the domain.
A substitution may also duplicate a bit or permute addresses. All cost parameters remain
those of the original p-bit table. -/
theorem passesTest.restrict {p m : ℕ} {f : BoolFun (Fin p)} (ok : passesTest f)
    (σ : Fin p → Fin m ⊕ 𝔽₂)
    (B : Fin (players p) → Set (Fin m)) (disj : DisjointBlocks B) :
    HasProtocol (fun i ↦ foreheadView (B i)) (Nat.sqrt p)
      (fun x ↦ f (Sum.elim x id ∘ σ)) := by
  classical
  let U (i : Fin (players p)) : Set (Fin p) :=
    {j | ∃ k ∈ B i, σ j = .inl k}
  have pair : DisjointBlocks U := by
    intro i i' ne
    apply Set.disjoint_left.mpr
    rintro j ⟨k, hk, e⟩ ⟨l, hl, e'⟩
    have eq : k = l := Sum.inl.inj (e.symm.trans e')
    exact Set.disjoint_left.mp (disj ne) hk (eq.symm ▸ hl)
  have orig : HasProtocol (fun i ↦ foreheadView (U i)) (Nat.sqrt p) f := by
    simpa using ok ∅ 0 U pair
  obtain ⟨π, cost, run⟩ := orig
  let fill (i : Fin (players p)) (w : ↥(B i)ᶜ → 𝔽₂) : Fin m → 𝔽₂ :=
    fun k ↦ if h : k ∈ (B i)ᶜ then w ⟨k, h⟩ else 0
  let get (i : Fin (players p)) (w : ↥(B i)ᶜ → 𝔽₂) :=
    foreheadView (U i) (Sum.elim (fill i w) id ∘ σ)
  obtain ⟨ρ, same, correct⟩ := reassign (W := fun i ↦ ↥(B i)ᶜ → 𝔽₂) id get π
  refine ⟨ρ, by rw [same]; exact cost, ?_⟩
  intro x
  refine (correct _).trans (Eq.trans ?_ (run _))
  apply congrArg (fun v ↦ π.run v)
  funext i j
  change Sum.elim (fill i (foreheadView (B i) x)) id (σ j.1) =
    Sum.elim x id (σ j.1)
  cases e : σ j.1 with
  | inr b => rfl
  | inl k =>
    have hk : k ∈ (B i)ᶜ := fun mem ↦ j.2 ⟨k, mem, e⟩
    change fill i (foreheadView (B i) x) k = x k
    unfold fill
    rw [dif_pos hk]
    rfl

end SumsOfProducts
