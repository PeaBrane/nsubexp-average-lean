import Mathlib.InformationTheory.Hamming

/-! # Splitting the two copies of each coordinate by a Boolean word -/

namespace Front

open Finset

variable {X : Type}

theorem flip_omissions [Fintype X] [DecidableEq X] (E : Finset X) (u v : X → Bool) :
    ∃ W : Finset (X × Bool),
      W.card = hammingDist (fun e : E ↦ u e) (fun e : E ↦ v e) ∧
      ∀ z ∈ W, z.1 ∈ E ∧ z.2 = u z.1 ∧ z.2 = !(v z.1) := by
  let D := univ.filter fun e : E ↦ u e ≠ v e
  let tag : E → X × Bool := fun e ↦ (e.val, u e)
  have hi : Function.Injective tag := by
    intro e f h
    exact Subtype.ext (congrArg Prod.fst h)
  refine ⟨D.image tag, card_image_of_injective D hi, ?_⟩
  intro z hz
  obtain ⟨e, he, rfl⟩ := mem_image.mp hz
  have flip (b c : Bool) (h : b ≠ c) : b = !c := by
    cases b <;> cases c <;> simp_all
  exact ⟨e.property, rfl, flip (u e) (v e) (mem_filter.mp he).2⟩

/-- Read the copy selected by u first and the other copy second. -/
def orientEquiv (u : X → Bool) : (X × Bool → Bool) ≃ (X → Bool) × (X → Bool) where
  toFun w := (fun e ↦ w (e, u e), fun e ↦ w (e, !(u e)))
  invFun p z := if z.2 = u z.1 then p.1 z.1 else p.2 z.1
  left_inv w := by
    funext z
    obtain ⟨e, b⟩ := z
    cases h : u e <;> cases b <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext e
      simp
    · funext e
      cases h : u e <;> simp [h]

@[simp] theorem orientEquiv_fst (u : X → Bool) (w : X × Bool → Bool) (e : X) :
    (orientEquiv u w).1 e = w (e, u e) := rfl

@[simp] theorem orientEquiv_snd (u : X → Bool) (w : X × Bool → Bool) (e : X) :
    (orientEquiv u w).2 e = w (e, !(u e)) := rfl

@[simp] theorem orientEquiv_symm_fst (u : X → Bool) (p : (X → Bool) × (X → Bool)) (e : X) :
    (orientEquiv u).symm p (e, u e) = p.1 e := by
  change (if u e = u e then p.1 e else p.2 e) = p.1 e
  exact if_pos rfl

@[simp] theorem orientEquiv_symm_snd (u : X → Bool) (p : (X → Bool) × (X → Bool)) (e : X) :
    (orientEquiv u).symm p (e, !(u e)) = p.2 e := by
  change (if (!(u e)) = u e then p.1 e else p.2 e) = p.2 e
  have hn : (!(u e)) ≠ u e := by cases h : u e <;> decide
  exact if_neg hn

end Front
