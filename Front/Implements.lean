import Front.LeafCorrect

namespace Front

/-- A row program with a fixed order on the inputs and outputs of a network. -/
def Network.Implements {I X J : Type} (N : Network I X J) (cs : RowCode)
    {n m : ℕ} (keys : N.Key ≃ Fin n) (out : Points I X ≃ Fin m) : Prop :=
  Wired n cs m ∧
  ∀ (R : Type) [CommRing R] (z : ℕ → R) (x : Points I X),
    evalRow cs z (out x).val = N.restore (fun a => z (keys a).val) x

theorem Network.base_implements {I X J : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] (U : J → Finset X)
    (i : I) (xs : List X) {n m : ℕ} (e : LeafIndex U ≃ Fin n) (f : Finset X ≃ Fin m)
    (out : Points I X ≃ Fin m) (output : ∀ x, out x = f (readSubset i x))
    (keys : List (LeafIndex U)) (d : LeafIndex U) (t : ℕ)
    (nd : keys.Nodup) (cover : ∀ a, a ∈ keys) (len : keys.length ≤ 2 ^ t) :
    (Network.base i xs U).Implements (leafRows U e f keys d xs t) e out := by
  refine ⟨leafRows_wired .., ?_⟩
  intro R _ z x
  rw [output]
  exact leafRows_eval _ _ _ _ _ _ _ nd cover len z i x

end Front
