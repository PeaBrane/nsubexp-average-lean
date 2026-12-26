import Front.RankIO

namespace Front

variable {X : Type} [DecidableEq X] (S : Finset (Finset X)) (u : Finset X → SubsetLabel)

theorem sourceLabel_injective (hu : Function.Injective u) :
    Function.Injective (sourceLabel S u) := by
  rintro ((a | a) | a) ((b | b) | b) h <;>
    have tag := congrArg (fun t : RankKey ↦ t.1.val) h <;>
    norm_num [sourceLabel] at tag
  · have eq : a = b := hu (congrArg Prod.snd h)
    rw [eq]
  · have eq : a = b := hu (congrArg Prod.snd h)
    rw [eq]
  · have eq : a = b := Subtype.ext (hu (congrArg Prod.snd h))
    rw [eq]

theorem fillGate_eq (hu : Function.Injective u) {t : ℕ} (p : ↥S ≃ Fin t)
    (k : RankSlot (Finset X)) :
    fillGate (serial p (fun s ↦ u s.val)) (k.1, u k.2) =
      mapGate (sourceLabel S u) (carry (fillSource S k)) := by
  have mem : u k.2 ∈ serial p (fun s ↦ u s.val) ↔ k.2 ∈ S := by
    rw [serial_keys p]
    constructor
    · intro h
      obtain ⟨s, _, eq⟩ := List.mem_map.mp h
      have same : s.val = k.2 := hu eq
      exact same ▸ s.property
    · intro h
      exact List.mem_map.mpr ⟨⟨k.2, h⟩, serial_onto p _, rfl⟩
  simp only [fillGate, mem, fillSource]
  split_ifs <;> rfl

end Front
