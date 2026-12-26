import Front.MaskProgram
import Front.SerialExist

namespace Front

theorem pick_serial {A : Type} {m t : ℕ} (e : A ≃ Fin m) (u : A → SubsetLabel)
    (hu : Function.Injective u) (test : SubsetLabel → Bool) (P : A → Prop)
    (ht : ∀ i, test (u i) = true ↔ P i) (T : Finset A) (big : t ≤ T.card)
    (good : ∀ i ∈ T, P i) :
    ∃ (S : Finset A) (p : ↥S ≃ Fin t), (∀ i ∈ S, P i) ∧
      ((serial e u).filter test).take t = serial p (fun s => u s.val) := by
  classical
  let ys := (serial e u).filter test
  have nd : ys.Nodup := List.Nodup.filter test (serial_nodup e u hu)
  have sub : T.image u ⊆ ys.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, (ht i).mpr (good i hi)⟩)
    rw [serial_keys e u]
    exact List.mem_map_of_mem (f := u) (serial_onto e i)
  have many : t ≤ ys.length := calc
    _ ≤ T.card := big
    _ = (T.image u).card := (Finset.card_image_of_injective T hu).symm
    _ ≤ ys.toFinset.card := Finset.card_le_card sub
    _ = ys.length := List.toFinset_card_of_nodup nd
  let chosen := ys.take t
  have len : chosen.length = t := List.length_take_of_le many
  have unique : chosen.Nodup := by
    have h : (ys.take t ++ ys.drop t).Nodup := by rw [List.take_append_drop]; exact nd
    exact (List.nodup_append.mp h).1
  let S := (serial e id).toFinset.filter fun i => u i ∈ chosen
  have hs (i : A) : i ∈ S ↔ u i ∈ chosen := by simp [S, serial_onto e i]
  have labels (y : SubsetLabel) : y ∈ chosen ↔ ∃ i : ↥S, u i.val = y := by
    constructor
    · intro hy
      have hy' : y ∈ ys := List.mem_of_mem_take hy
      have raw := (List.mem_filter.mp hy').1
      rw [serial_keys e u] at raw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp raw
      exact ⟨⟨i, (hs i).mpr hy⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (hs i.val).mp i.property
  have order := serial_exists (fun i : ↥S => u i.val)
    (fun _ _ h => Subtype.ext (hu h)) chosen unique labels
  rw [len] at order
  obtain ⟨p, hp⟩ := order
  refine ⟨S, p, ?_, hp.symm⟩
  intro i hi
  have member : u i ∈ ys := List.mem_of_mem_take ((hs i).mp hi)
  exact (ht i).mp (List.mem_filter.mp member).2

end Front
