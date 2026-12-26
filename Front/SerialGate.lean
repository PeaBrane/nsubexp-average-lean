import Front.ListLayer
import Front.SubsetGroup

namespace Front

variable {A B C D T V : Type} {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m)
    (u : A → C) (v : B → D)

theorem serial_length : (serial e u).length = n := List.length_ofFn

theorem serial_keys : serial e u = (serial e id).map u := by
  simp [serial, List.map_ofFn, Function.comp_def]

theorem serial_onto (a : A) : a ∈ serial e id :=
  List.mem_ofFn.mpr ⟨e a, by simp⟩

theorem serial_nodup (hu : Function.Injective u) : (serial e u).Nodup :=
  List.nodup_ofFn_ofInjective (hu.comp e.symm.injective)

theorem serial_idx [DecidableEq C] (hu : Function.Injective u) (a : A) :
    (serial e u).idxOf (u a) = (e a).val := by
  have hi : (e a).val < (serial e u).length := by rw [serial_length]; exact (e a).isLt
  have at_a : (serial e u)[(e a).val] = u a := by simp [serial, List.getElem_ofFn]
  rw [← at_a]
  exact idxOf_position _ (serial_nodup e u hu) _ hi

theorem numbered_eq [DecidableEq C] (hu : Function.Injective u)
    (gate : B → IndexedGate A) (g : D → IndexedGate C)
    (eq : ∀ b, g (v b) = mapGate u (gate b)) :
    numbered (serial e u) (serial f v) g = indexLayer e f gate := by
  unfold numbered indexLayer
  rw [serial_length]
  congr 1
  unfold serial
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change mapGate (fun a => (serial e u).idxOf a) (g (v (f.symm i))) = _
  rw [eq]
  simp only [mapGate, addressGate, serial_idx _ _ hu]

theorem listed_eq [DecidableEq C] (hu : Function.Injective u) (param : T → V)
    (gate : T → A → IndexedGate A) (g : V → C → IndexedGate C) (ts : List T)
    (eq : ∀ t a, g (param t) (u a) = mapGate u (gate t a)) :
    listed (serial e u) g (ts.map param) = indexCode e gate ts := by
  rw [listed, List.map_map, indexCode]
  exact List.map_congr_left fun t _ => numbered_eq e e u u hu (gate t) (g (param t)) (eq t)

end Front
