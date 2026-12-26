import Front.RouteProgram
import Front.WordScan
import Front.ViewOmissions

namespace Front
open Finset

variable {J : Type} [Fintype J] {a l s N : ℕ}

def suffixLabels (e : J ≃ Fin (2 ^ a)) (U : J → Finset (Prefix a ⊕ Fin l)) :=
  viewSets Fin.val (List.finRange l) (fun j => (U j).toRight) (serial e id)

theorem buildOrientations_spec (e : J ≃ Fin (2 ^ a))
    (U : J → Finset (Prefix a ⊕ Fin l)) (hu : ∀ j, s ≤ (U j).card)
    (big : 8 * (a + prefixWidth a) ≤ s - prefixWidth a) (fit : 2 ^ l ≤ N)
    {S : Finset (Finset (Slots a))} (p : ↥S ≃ Fin (2 ^ prefixWidth a))
    (sels : LabelList) (size : sels.length = 2 ^ prefixWidth a) :
    ∃ u : Finset (Slots a) → Fin l → Bool,
      buildOrientations l (List.range N) (suffixLabels e U) sels =
        serial p (fun c => viewLabel Fin.val (List.finRange l) (u c.val)) ∧
      ∀ C D, C ∈ S → D ∈ S → C ≠ D → ∀ j,
        (s - prefixWidth a) / 4 ≤ (jointSet (U j) (u C) (u D)).card := by
  letI : Nonempty J := ⟨e.symm ⟨0,Nat.two_pow_pos _⟩⟩
  have large (j : J) : 8 * (a + prefixWidth a) ≤ (U j).toRight.card := by
    have sum := card_toLeft_add_card_toRight (u := U j)
    have left := card_le_univ (U j).toLeft
    rw [Fintype.card_fin] at left
    have h := hu j
    omega
  have small : 2 ^ prefixWidth a * Fintype.card J ≤ 2 ^ (a + prefixWidth a) := by
    rw [Fintype.card_congr e, Fintype.card_fin, pow_add, mul_comm]
  obtain ⟨v, out, far⟩ := scanWords_spec fit (fun j => (U j).toRight)
    (serial e id) (serial_onto e) large small
  refine ⟨orientation p v, ?_, joint_lower p v U hu far⟩
  rw [buildOrientations, size, suffixLabels, out]
  unfold serial
  apply congrArg List.ofFn
  funext i
  simp only [orientation, dif_pos (p.symm i).property]
  change _ = viewLabel Fin.val (List.finRange l) (v (p (p.symm i)))
  rw [Equiv.apply_symm_apply]

end Front
