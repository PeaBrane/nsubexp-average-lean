import Front.Step
import Front.RightSize

namespace Front
open Finset

variable {I E X P J R : Type} [DecidableEq X]
    (g : Parent I X P J R) (u : Finset E → X → Bool) (q : Finset E → Points (I × Bool) P)
    (U : J → Finset (P ⊕ X)) (L : J → Finset X) {s : ℕ}

theorem split_omits (hU : ∀ j i, Omits i (U j) (g j i))
    (hL : ∀ j, s ≤ (L j).card ∧ ∀ e ∈ L j, Sum.inr e ∈ U j)
    (b : Bool) (j : J) (C : Finset E) :
    ∃ V : Finset (X × Bool), s ≤ V.card ∧ ∀ i, Omits i V (splitTerm g u q b j C i) := by
  obtain ⟨V, hcard, hV⟩ := tag_suffix (L j) (fun e ↦ if b then !(u C e) else u C e)
  refine ⟨V, (hL j).1.trans_eq hcard.symm, fun i ↦ ?_⟩
  refine (hU j (i, b)).decode (u C) (q C) (V := V) ?_
  intro z hz
  obtain ⟨he, htag⟩ := hV z hz
  exact ⟨(hL j).2 z.1 he, htag⟩

theorem shared_omits [Mul R] (hU : ∀ j i, Omits i (U j) (g j i))
    (hL : ∀ j, ∀ e ∈ L j, Sum.inr e ∈ U j)
    (j : J) (C D : Finset E) (V : Finset (X × Bool))
    (hv : ∀ z ∈ V, z.1 ∈ L j ∧ z.2 = u C z.1 ∧ z.2 = !(u D z.1)) :
    ∀ i, Omits i V (fun z ↦ splitTerm g u q false j C i z * splitTerm g u q true j D i z) := by
  intro i
  have hC : Omits i V (splitTerm g u q false j C i) := by
    refine (hU j (i, false)).decode (u C) (q C) (V := V) ?_
    intro z hz
    exact ⟨hL j z.1 (hv z hz).1, (hv z hz).2.1⟩
  have hD : Omits i V (splitTerm g u q true j D i) := by
    refine (hU j (i, true)).decode (u D) (q D) (V := V) ?_
    intro z hz
    exact ⟨hL j z.1 (hv z hz).1, (hv z hz).2.2⟩
  exact hC.mul hD

end Front
