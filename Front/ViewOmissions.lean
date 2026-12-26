import Front.MaskProgram
import Front.RouteExist

namespace Front
open Finset

def orientation {X : Type} [DecidableEq X] {S : Finset (Finset X)} {n l : ℕ}
    (p : ↥S ≃ Fin n) (v : Fin n → Fin l → Bool) (C : Finset X) :=
  if h : C ∈ S then v (p ⟨C,h⟩) else fun _ => false

theorem joint_lower {J X : Type} [DecidableEq X] {S : Finset (Finset X)} {n l a s : ℕ}
    (p : ↥S ≃ Fin n) (v : Fin n → Fin l → Bool) (U : J → Finset (Prefix a ⊕ Fin l))
    (hu : ∀ j, s ≤ (U j).card)
    (hsep : ∀ i k, i ≠ k → ∀ j, (U j).toRight.card / 4 <
      projectionCost (fun j => (U j).toRight) j (v i) (v k)) :
    ∀ C D, C ∈ S → D ∈ S → C ≠ D → ∀ j,
      (s - prefixWidth a) / 4 ≤ (jointSet (U j) (orientation p v C) (orientation p v D)).card := by
  intro C D hc hd ne j
  have diff : p ⟨C,hc⟩ ≠ p ⟨D,hd⟩ := fun h => ne (congrArg Subtype.val (p.injective h))
  have size : s - prefixWidth a ≤ (U j).toRight.card := by
    have sum := card_toLeft_add_card_toRight (u := U j)
    have left := card_le_univ (U j).toLeft
    rw [Fintype.card_fin] at left
    have bound := hu j
    omega
  obtain ⟨W, count, both⟩ := flip_omissions (U j).toRight (v (p ⟨C,hc⟩)) (v (p ⟨D,hd⟩))
  have dist := (hsep _ _ diff j).trans_eq count.symm
  simp only [orientation, dif_pos hc, dif_pos hd]
  refine ((Nat.div_le_div_right size).trans dist.le).trans (card_le_card ?_)
  intro z hz
  obtain ⟨hx, hv, hw⟩ := both z hz
  exact mem_inter.mpr ⟨(sideSet_mem ..).mpr ⟨mem_toRight.mp hx, hv⟩,
    (sideSet_mem ..).mpr ⟨mem_toRight.mp hx, hw⟩⟩

end Front
