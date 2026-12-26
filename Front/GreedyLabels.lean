import Front.GreedyTime
import Front.GreedyMap
import Front.GreedyViews

namespace Front
open Finset

variable {X I : Type} [Fintype X] [DecidableEq X] (c : X → ℕ) (xs : List X)

def viewLabel (x : X → Bool) := labelSet c xs (univ.filter fun i => x i)

theorem mem_viewLabel (hc : Function.Injective c) (cover : ∀ x, x ∈ xs)
    (x : X → Bool) (i : X) : c i ∈ viewLabel c xs x ↔ x i = true := by
  rw [viewLabel, mem_labelSet c xs hc cover]
  simp

theorem differing_count (hc : Function.Injective c) (cover : ∀ x, x ∈ xs)
    (nd : xs.Nodup) (s : Finset X) (x y : X → Bool) :
    ((labelSet c xs s).filter (different (viewLabel c xs x) (viewLabel c xs y))).length =
      hammingDist (fun e : s => x e) (fun e : s => y e) := by
  let words := (labelSet c xs s).filter (different (viewLabel c xs x) (viewLabel c xs y))
  let keys := univ.filter fun e : s => x e ≠ y e
  let tag : s → ℕ := fun e => c e
  have ht : Function.Injective tag := fun _ _ h => Subtype.ext (hc h)
  have unique : words.Nodup :=
    List.Nodup.filter _ (List.Nodup.map hc (List.Nodup.filter _ nd))
  have test (i : X) : different (viewLabel c xs x) (viewLabel c xs y) (c i) = true ↔
      x i ≠ y i := by
    simp [different, mem_viewLabel c xs hc cover]
  have same : words.toFinset = keys.image tag := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro hj
      obtain ⟨hi, ok⟩ := List.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
      have mem := (mem_labelSet c xs hc cover i s).mp hi
      exact ⟨⟨i,mem⟩,mem_filter.mpr ⟨mem_univ _,(test i).mp ok⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact List.mem_filter.mpr ⟨(mem_labelSet c xs hc cover i s).mpr i.property,
        (test i).mpr (mem_filter.mp hi).2⟩
  change words.length = keys.card
  rw [← List.toFinset_card_of_nodup unique, same, card_image_of_injective _ ht]

end Front
