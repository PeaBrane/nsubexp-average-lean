import Front.ListLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {X A B T : Type} {x : X ↪ List Bool} {a : A ↪ List Bool}
  {b : B ↪ List Bool} {t : T ↪ List Bool} [DecidableEq A]

private theorem number_time {keys : X → List A} {key : X → A}
    (hk : ComputableInPolyTime keys x (encList a)) (hi : ComputableInPolyTime key x a) :
    ComputableInPolyTime (fun z ↦ (keys z).idxOf (key z)) x encNat := by
  exact unary_to_binary.comp ((idxOf a).comp (hk.prod hi))

theorem numbered_time {keys : X → List A} {outs : X → List B} {g : X → B → IndexedGate A}
    (hk : ComputableInPolyTime keys x (encList a)) (ho : ComputableInPolyTime outs x (encList b))
    (hg : ComputableInPolyTime (fun z : X × B ↦ g z.1 z.2) (encProd x b) (encIndexGate a)) :
    ComputableInPolyTime (fun z ↦ numbered (keys z) (outs z) (g z)) x encRowLayer := by
  have keys' := hk.comp (fst x b)
  unfold encIndexGate at hg
  have body : ComputableInPolyTime
      (fun z : X × B ↦ mapGate (fun i ↦ (keys z.1).idxOf i) (g z.1 z.2))
      (encProd x b) encLaneGate :=
    hg.fst'.prod ((number_time keys' hg.snd'.fst').prod (number_time keys' hg.snd'.snd'))
  exact (unary_to_binary.comp (length_list' hk)).prod
    (mapWithInput (f := fun z y ↦ mapGate (fun i ↦ (keys z).idxOf i) (g z y)) ho body)

theorem listed_time {keys : X → List A} {ts : X → List T} {g : X → T → A → IndexedGate A}
    (hk : ComputableInPolyTime keys x (encList a)) (ht : ComputableInPolyTime ts x (encList t))
    (hg : ComputableInPolyTime (fun z : (X × T) × A ↦ g z.1.1 z.1.2 z.2)
      (encProd (encProd x t) a) (encIndexGate a)) :
    ComputableInPolyTime (fun z ↦ listed (keys z) (g z) (ts z)) x encRowCode := by
  have keys' := hk.comp (fst x t)
  exact mapWithInput (f := fun z u ↦ numbered (keys z) (keys z) (g z u)) ht
    (numbered_time (g := fun z : X × T ↦ g z.1 z.2) keys' keys' hg)

end Front
