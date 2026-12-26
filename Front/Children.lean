import Front.Step
import Front.Masked
import Front.PairSplit

namespace Front

open Finset

variable {I E X P J R : Type} [Fintype I] [Nonempty I] [Fintype J] [CommRing R]
  [DecidableEq E] [Fintype X] (S : Finset (Finset E)) (W : J → Finset E)
  (g : Parent I X P J R) (u : Finset E → X → Bool) (q : Finset E → Points (I × Bool) P)
  {s : ℕ}

theorem left_child (room : s ≤ Fintype.card (X × Bool))
    (good : ∀ j C, C ∈ S → ∃ U : Finset (X × Bool),
      s ≤ U.card ∧ ∀ i, Omits i U (splitTerm g u q false j C i)) (A : Finset E) :
    Presented (J × ↥S) s (fun z ↦ pairLeft S W (half g u q false z) A) := by
  simpa only [pairLeft_sigma, half] using
    present_mask room (fun t : J × ↥S ↦ t.2.val ∩ W t.1 = A)
      (fun t ↦ splitTerm g u q false t.1 t.2.val) (fun t _ ↦ good t.1 t.2.val t.2.property)

theorem right_child (room : s ≤ Fintype.card (X × Bool))
    (good : ∀ j C, C ∈ S → ∃ U : Finset (X × Bool),
      s ≤ U.card ∧ ∀ i, Omits i U (splitTerm g u q true j C i)) (A : Finset E) :
    Presented (J × ↥S) s (fun z ↦ pairRight S W (half g u q true z) A) := by
  simpa only [pairRight_sigma, half] using
    present_mask room (fun t : J × ↥S ↦ t.2.val \ W t.1 = A)
      (fun t ↦ splitTerm g u q true t.1 t.2.val) (fun t _ ↦ good t.1 t.2.val t.2.property)

end Front
