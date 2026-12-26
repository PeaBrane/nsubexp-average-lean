import Front.Children
import Front.Correction
import Front.Common
import Front.SelectViews

/-! One reduction step for table presentations. The new omissions work
simultaneously at every choice of the fixed prefixes. -/
namespace Front
open Finset

variable {I E X P J R : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [CommRing R] [DecidableEq E] [DecidableEq X] [Fintype X] [Fintype P]

theorem Presented.reduce {s b : ℕ} {f : Points (I × Bool) (P ⊕ X) → R}
    (h : Presented J s f) (S : Finset (Finset E)) (W : J → Finset E)
    (good : ∀ C ∈ S, SelectorAdmissible W C)
    (big : 8 * b ≤ s - Fintype.card P) (small : S.card * Fintype.card J ≤ 2 ^ b) :
    ∃ u : Finset E → X → Bool, ∀ q : Finset E → Points (I × Bool) P,
      Reduces S J ((s - Fintype.card P) / 4) u q f := by
  obtain ⟨g, om, eq⟩ := h
  choose U size hidden using om
  obtain ⟨L, hL⟩ := trim_suffix U size
  obtain ⟨u, hu⟩ := select_views S L (fun j => big.trans (hL j).1) small
  refine ⟨u, fun q => ?_⟩
  let t := (s - Fintype.card P) / 4
  have room : t ≤ Fintype.card (X × Bool) := by
    let j := Classical.arbitrary J
    have bound := (hL j).1.trans (card_le_univ _)
    rw [Fintype.card_prod, Fintype.card_bool]
    unfold t
    omega
  have part (b : Bool) (j : J) (C : Finset E) :
      ∃ V : Finset (X × Bool), t ≤ V.card ∧ ∀ i, Omits i V (splitTerm g u q b j C i) :=
    split_omits g u q U L hidden (fun k => ⟨(Nat.div_le_self _ 4).trans (hL k).1, (hL k).2⟩) b j C
  refine ⟨fun A z => pairLeft S W (half g u q false z) A,
    fun B z => pairRight S W (half g u q true z) B,
    fun C z => pairCorrection S W (half g u q false z) (half g u q true z) C,
    left_child S W g u q room (fun j C _ => part false j C),
    right_child S W g u q room (fun j C _ => part true j C), ?_, ?_⟩
  · intro A _
    refine correction_child S W g u q room ?_ A
    intro j C D hC hD ne
    obtain ⟨V, large, both⟩ := hu C D hC hD ne j
    refine ⟨V, (Nat.div_le_div_right (hL j).1).trans large.le, ?_⟩
    exact shared_omits g u q U L hidden (fun k => (hL k).2) j C D V both
  · intro C hC z
    unfold rebuild
    rw [recover_diagonal S W (half g u q false z) (half g u q true z) C (good C hC) hC, eq]
    exact sum_congr rfl (fun j _ => prod_halves (fun i => g j i (decodePair (u C) (q C) z)))

end Front
