import Front.LeafGates

namespace Front
open Finset

variable {J X R : Type} [Fintype X] [DecidableEq X] [CommRing R] (U : J → Finset X)

def leafExtend (v : LeafIndex U → R) (j : J) (s : Finset X) :=
  if h : s ∈ (univ \ U j).powerset then v ⟨j, ⟨s, h⟩⟩ else 0

private theorem visible_fold (v : LeafIndex U → R) (xs : List X) (a : LeafIndex U) :
    xs.foldl (fun y i b ↦ evalIndexed y (visibleGate U i b)) v a =
      runLayers (-1 : R) xs (leafExtend U v a.1) a.2.val := by
  induction xs using List.reverseRecOn generalizing a with
  | nil =>
    rcases a with ⟨j, s, hs⟩
    change v ⟨j, ⟨s, hs⟩⟩ = leafExtend U v j s
    rw [leafExtend, dif_pos hs]
  | append_singleton xs i ih =>
    let y := xs.foldl (fun y t b ↦ evalIndexed y (visibleGate U t b)) v
    let f := runLayers (-1 : R) xs (leafExtend U v a.1)
    have self : y a = f a.2.val := ih a
    have smaller : y (visibleDrop U i a) = f (a.2.val.erase i) := ih (visibleDrop U i a)
    simp only [runLayers, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change evalIndexed y (visibleGate U i a) = layer (-1 : R) i f a.2.val
    by_cases h : i ∈ a.2.val
    · rw [visibleGate, if_pos h, layer, if_pos h]
      change y a - y (visibleDrop U i a) = _
      rw [self, smaller, neg_one_mul, sub_eq_add_neg]
    · rw [visibleGate, if_neg h, layer, if_neg h]
      exact self

theorem visibleGate_eval {n : ℕ} (e : LeafIndex U ≃ Fin n) (xs : List X) (z : ℕ → R)
    (a : LeafIndex U) :
    evalRow (indexCode e (visibleGate U) xs) z (e a).val =
      leafTerm xs (U a.1) (leafExtend U (fun b ↦ z (e b).val) a.1) a.2.val := by
  have hd : Disjoint a.2.val (U a.1) := subset_univ_sdiff_iff.mp (mem_powerset.mp a.2.property)
  refine (congrFun (indexCode_eval e (visibleGate U) xs z) a).trans ?_
  rw [visible_fold, leafTerm, if_pos hd]
  exact layers_filter _ _ _ _ _ hd

theorem subsetGate_eval {m : ℕ} (f : Finset X ≃ Fin m) (xs : List X) (z : ℕ → R) (s : Finset X) :
    evalRow (indexCode f subsetGate xs) z (f s).val =
      runLayers (1 : R) xs (fun b ↦ z (f b).val) s := by
  have step : (fun (y : Finset X → R) i t ↦ evalIndexed y (subsetGate i t)) =
      (fun y i ↦ layer (1 : R) i y) := by
    funext y i t
    by_cases h : i ∈ t <;> simp [subsetGate, h, evalIndexed, ringOp, layer]
  refine (congrFun (indexCode_eval f subsetGate xs z) s).trans ?_
  unfold runLayers
  rw [step]

end Front
