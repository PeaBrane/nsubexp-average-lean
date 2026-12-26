import Front.RawBranch
import Front.RawSpec

namespace Front

theorem serial_flat {A B C : Type} {m n : ℕ} (e : A ≃ Fin m) (k : B ≃ Fin n)
    (v : A × B → C) :
    serial (blockOrder e k) v = (serial e id).flatMap (fun x => serial k (fun y => v (x,y))) := by
  have pair := congrArg (List.map v) (serial_block e k id id)
  simp only [List.map_flatMap, List.map_map, serial_map, Function.comp_def, id_eq] at pair
  exact pair

theorem rawBranch_spec {A I X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    {d a n m t : ℕ} {U : J → Finset X} (tree : Schedule d I X J U)
    (i : I ≃ Fin (2^d)) (c : X ≃ Fin n) (e : J ≃ Fin (2^a)) (keys : tree.network.Key ≃ Fin m)
    (order : A ≃ Fin t) (label : A → SubsetLabel)
    (f : RawStep) (b : MergeMeta × ℕ) (tag : Bool × Bool)
    (g : A → Factors I X J (ReadProduct RawSlot))
    (ok : ∀ w j u z, f (b,tag,label w) (rawRequest i c e j u z) = g w j u z) :
    rawBranch f b tag (serial order label) (rawSerial tree i c e keys) =
      serial (blockOrder order keys) (fun v => encodeReads (tree.network.load (g v.1) v.2)) := by
  unfold rawBranch rawSerial pairs
  rw [← serial_block,serial_map]
  apply congrArg (serial _)
  funext v
  rw [rawExpand_eq, Schedule.requests_subst]
  have same : (fun j u z => f (b,tag,label v.1) (rawRequest i c e j u z)) = g v.1 :=
    funext fun j => funext fun u => funext fun z => ok v.1 j u z
  rw [same]

end Front
