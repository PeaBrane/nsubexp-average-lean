import Front.Common
import Front.SelectViews

/-! The omissions in both sorts of child depend on parent omissions and
the orientations alone. In particular no prefix values enter these sets. -/
namespace Front
open Finset

variable {P X E J : Type} [Fintype P] [Fintype X] [Fintype J]
  [DecidableEq X] [DecidableEq E]

def sideSet (U : Finset (P ⊕ X)) (v : X → Bool) (b : Bool) : Finset (X × Bool) :=
  U.toRight.image fun x => (x, if b then !(v x) else v x)

def jointSet (U : Finset (P ⊕ X)) (v w : X → Bool) : Finset (X × Bool) :=
  (sideSet U v false) ∩ (sideSet U w true)

theorem sideSet_mem (z : X × Bool) (U : Finset (P ⊕ X)) (v : X → Bool) (b : Bool) :
    z ∈ sideSet U v b ↔ Sum.inr z.1 ∈ U ∧ z.2 = (if b then !(v z.1) else v z.1) := by
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨mem_toRight.mp hx, rfl⟩
  · rintro ⟨h, e⟩
    exact mem_image.mpr ⟨z.1, mem_toRight.mpr h, Prod.ext rfl e.symm⟩

theorem sideSet_size (U : Finset (P ⊕ X)) (v : X → Bool) (b : Bool) :
    U.card - Fintype.card P ≤ (sideSet U v b).card := by
  have sum := card_toLeft_add_card_toRight (u := U)
  have le := card_le_univ U.toLeft
  unfold sideSet
  rw [card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  omega

theorem fixed_views {s a : ℕ} (S : Finset (Finset E)) (U : J → Finset (P ⊕ X))
    (size : ∀ j, s ≤ (U j).card)
    (large : 8 * a ≤ s - Fintype.card P) (small : S.card * Fintype.card J ≤ 2 ^ a) :
    ∃ u : Finset E → X → Bool, ∀ C D, C ∈ S → D ∈ S → C ≠ D → ∀ j,
      (s - Fintype.card P) / 4 ≤ (jointSet (U j) (u C) (u D)).card := by
  obtain ⟨L, hl⟩ := trim_suffix U size
  obtain ⟨u, hu⟩ := select_views S L (fun j => large.trans (hl j).1) small
  refine ⟨u, fun C D hc hd ne j => ?_⟩
  obtain ⟨W, hw, sub⟩ := hu C D hc hd ne j
  refine ((Nat.div_le_div_right (hl j).1).trans hw.le).trans (card_le_card ?_)
  intro z hz
  obtain ⟨hx, hv, hw⟩ := sub z hz
  exact mem_inter.mpr ⟨(sideSet_mem ..).mpr ⟨(hl j).2 _ hx, hv⟩,
    (sideSet_mem ..).mpr ⟨(hl j).2 _ hx, hw⟩⟩

variable {I R : Type} (g : Parent I X P J R) (u : Finset E → X → Bool)
    (q : Finset E → Points (I × Bool) P) (U : J → Finset (P ⊕ X))

theorem sideSet_omits (hidden : ∀ j i, Omits i (U j) (g j i))
    (b : Bool) (j : J) (C : Finset E) (i : I) :
    Omits i (sideSet (U j) (u C) b) (splitTerm g u q b j C i) :=
  (hidden j (i,b)).decode (u C) (q C) (fun _ hz => (sideSet_mem ..).mp hz)

theorem jointSet_omits [Mul R] (hidden : ∀ j i, Omits i (U j) (g j i))
    (j : J) (C D : Finset E) (i : I) :
    Omits i (jointSet (U j) (u C) (u D))
      (fun z => splitTerm g u q false j C i z * splitTerm g u q true j D i z) := by
  have left : Omits i (jointSet (U j) (u C) (u D)) (splitTerm g u q false j C i) :=
    (hidden j (i,false)).decode (u C) (q C) (fun _ hz =>
      (sideSet_mem _ (U j) (u C) false).mp (mem_inter.mp hz).1)
  have right : Omits i (jointSet (U j) (u C) (u D)) (splitTerm g u q true j D i) :=
    (hidden j (i,true)).decode (u D) (q D) (fun _ hz =>
      (sideSet_mem _ (U j) (u D) true).mp (mem_inter.mp hz).2)
  exact left.mul right

end Front
