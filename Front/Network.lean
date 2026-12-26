import Front.ScheduleSize
import Front.SparseLeaf

/-! A finite family of input positions and the reconstruction from their values.
The same positions can be filled with symbolic instructions or ring values. -/
namespace Front

structure Network (I X J : Type) where
  Key : Type
  finite : Fintype Key
  load : ∀ {A : Type} [Zero A] [Mul A], Factors I X J A → Key → A
  restore : ∀ {R : Type} [CommRing R], (Key → R) → Points I X → R

namespace Network

variable {I X J R : Type} {d a l : ℕ}

def size (N : Network I X J) := @Fintype.card N.Key N.finite

def base [Fintype X] [DecidableEq X] [Fintype J] (i : I) (xs : List X) (U : J → Finset X) :
    Network I X J where
  Key := LeafIndex U
  finite := inferInstance
  load := leafLoad i U
  restore := leafFinish i xs U

variable (r : Routing I X J d a l)
  (L B : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels))
  (D : Network (Fin (2^d)) (Suffix l) (J × ↥r.sels × ↥r.sels))

def join : Network I X J where
  Key := GroupIndex d a ×
    (((Finset (Slots a) × L.Key) ⊕ (Finset (Slots a) × B.Key)) ⊕ (↥r.sels × D.Key))
  finite := by
    letI := L.finite
    letI := B.finite
    letI := D.finite
    infer_instance
  load g k := match k with
    | (b, .inl (.inl (A,t))) => L.load (r.side g false b A) t
    | (b, .inl (.inr (A,t))) => B.load (r.side g true b A) t
    | (b, .inr (C,t)) => D.load (r.joint g b C) t
  restore f :=
    r.combine (fun b A => L.restore (fun t => f (b,.inl (.inl (A,t)))))
      (fun b A => B.restore (fun t => f (b,.inl (.inr (A,t)))))
      (fun b C => D.restore (fun t => f (b,.inr (C,t))))

theorem join_size :
    (join r L B D).size =
      Fintype.card (GroupIndex d a) *
        (Fintype.card (Finset (Slots a)) * L.size +
         Fintype.card (Finset (Slots a)) * B.size +
         Fintype.card ↥r.sels * D.size) := by
  letI := L.finite
  letI := B.finite
  letI := D.finite
  change Fintype.card (GroupIndex d a ×
    (((Finset (Slots a) × L.Key) ⊕ (Finset (Slots a) × B.Key)) ⊕ (↥r.sels × D.Key))) = _
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  rfl

end Network

namespace Schedule

def network {d : ℕ} {I X J : Type} {U : J → Finset X} (tree : Schedule d I X J U)
    [Fintype X] [DecidableEq X] [Fintype J] : Network I X J :=
  match tree with
  | .leaf i _ xs _ _ _ _ _ => Network.base i xs U
  | .fork r left right diag => Network.join r left.network right.network diag.network

variable {d : ℕ} {I X J R : Type} {U : J → Finset X} (tree : Schedule d I X J U)
  [fx : Fintype X] [dx : DecidableEq X] [fj : Fintype J]

theorem network_size : tree.network.size = tree.inputs := by
  revert fx dx fj
  induction tree with
  | leaf =>
    intro _ _ _
    rw [network, inputs]
    exact leafIndex_card _
  | fork r left right diag hl hr hd =>
    intro _ _ _
    rw [network, Network.join_size, inputs, hl, hr, hd]

theorem restore_load [CommRing R] (g : Factors I X J R) :
    tree.network.restore (tree.network.load g) = tree.run g := by
  revert fx dx fj g
  induction tree with
  | leaf i unique xs once cover a terms room =>
    intro _ _ _ g
    rw [network, run]
    exact leafFinish_load i xs _ g once
  | fork r left right diag hl hr hd =>
    intro _ _ _ g
    rw [network, run]
    change r.combine (fun b A => left.network.restore (left.network.load (r.side g false b A)))
      (fun b A => right.network.restore (right.network.load (r.side g true b A)))
      (fun b C => diag.network.restore (diag.network.load (r.joint g b C))) = _
    congr 1
    · funext b A
      exact hl (r.side g false b A)
    · funext b A
      exact hr (r.side g true b A)
    · funext b C
      exact hd (r.joint g b C)

end Schedule
end Front
