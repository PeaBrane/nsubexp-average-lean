import Front.GroupMap
import Front.SerialGate

namespace Front

variable {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {n m : ℕ} (e : A ≃ Fin n) (f : B ≃ Fin m)
  (u : A → C) (v : B → D) (key : A → B) (label : C → D)

theorem listTotals_eq (hu : Function.Injective u) (hv : Function.Injective v)
    (comm : ∀ a, label (u a) = v (key a)) (d : A) (t : ℕ) :
    listTotals label (serial e u) (serial f v) (u d) t =
      (groupByKey key (serial e id)).code e f d t := by
  let q := groupByKey key (serial e id)
  let q' := groupByKey label (serial e u)
  have hstep : ∀ j a, q'.addAt (id j) (u a) = mapGate u (q.addAt j a) := by
    unfold q' q
    rw [serial_keys e u]
    exact groupByKey_addAt u v key label hu hv comm _
  have hlast : ∀ b, q'.first (u d) (v b) = mapGate u (q.first d b) := by
    unfold q' q
    rw [serial_keys e u]
    exact groupByKey_first u v key label hu hv comm _ d
  have hx := listed_eq e u hu id q.addAt q'.addAt (List.range t) hstep
  rw [List.map_id] at hx
  exact congrArg₂ (· ++ ·) hx
    (congrArg (fun x => [x]) (numbered_eq e f u v hu _ _ hlast))

end Front
