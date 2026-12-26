import Front.GroupPrefix
import Front.BranchSum

namespace Front.Routing
open Finset

variable {I X J R : Type} {d a l : ℕ} (r : Routing I X J d a l)
  (U : J → Finset X)

def sideSets (b : Bool) := sideHidden r.sels r.orient (mapOmissions r.cut U) b

def jointSets := jointHidden r.sels r.orient (mapOmissions r.cut U)

def side [Zero R] (g : Factors I X J R) (v : Bool) (b : GroupIndex d a) (A : Finset (Slots a)) :=
  sideFactors r.sels r.masks r.orient (r.prefixes b) (mapFactors r.pair r.cut g) v A

def joint [Zero R] [Mul R] (g : Factors I X J R) (b : GroupIndex d a) (C : ↥r.sels) :=
  jointFactors r.sels r.masks r.orient (r.prefixes b) (mapFactors r.pair r.cut g) C.val

variable [CommRing R] (g : Factors I X J R)

theorem side_omits [Fintype J] (hidden : ∀ j i, Omits i (U j) (g j i))
    (v : Bool) (b : GroupIndex d a) (A : Finset (Slots a)) :
    ∀ t k, Omits k (r.sideSets U v t) (r.side g v b A t k) :=
  sideFactors_omits r.sels r.masks r.orient (r.prefixes b) (mapOmissions r.cut U)
    (mapFactors r.pair r.cut g) (mapFactors_omits r.pair r.cut U g hidden) v A

theorem joint_omits [Fintype J] (hidden : ∀ j i, Omits i (U j) (g j i))
    (b : GroupIndex d a) (C : ↥r.sels) :
    ∀ t k, Omits k (r.jointSets U t) (r.joint g b C t k) :=
  jointFactors_omits r.sels r.masks r.orient (r.prefixes b) (mapOmissions r.cut U)
    (mapFactors r.pair r.cut g) (mapFactors_omits r.pair r.cut U g hidden) C.val

abbrev ChildPoints (d l : ℕ) := Points (Fin (2^d)) (Suffix l)

def combine
    (A B : GroupIndex d a → Finset (Slots a) → ChildPoints d l → R)
    (D : GroupIndex d a → ↥r.sels → ChildPoints d l → R) (x : Points I X) : R :=
  let y := r.assemble.symm x
  let b := y.1.1
  let C := y.1.2
  let z := y.2
  downRank r.order (fun T => A b T z) (fun T => B b T z) C.val.card C.val - D b C z

theorem combine_eq [Fintype I] [Fintype J] :
    r.combine (fun b A => factorSum (r.side g false b A))
      (fun b B => factorSum (r.side g true b B))
      (fun b C => factorSum (r.joint g b C)) = factorSum g := by
  funext x
  obtain ⟨⟨⟨b,C⟩,z⟩,rfl⟩ := r.assemble.surjective x
  simp only [combine, Equiv.symm_apply_apply]
  rw [assemble_eq]
  refine (joinFactors r.sels r.masks r.orient (r.prefixes b) (mapFactors r.pair r.cut g)
    r.order r.once r.cover C (r.admissible _ C.property) z).trans ?_
  exact mapFactors_sum r.pair r.cut g _

end Front.Routing
