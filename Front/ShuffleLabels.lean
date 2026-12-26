import Front.ChildLayout

namespace Front

private theorem tagRows_serial {A P : Type} {m k : ℕ} (b : Fin 6) (e : A ≃ Fin m)
    (g : P ≃ Fin k) (w : A → SubsetLabel) (v : P → SubsetLabel) :
    tagRows b (serial e w) (serial g v) =
      serial (blockOrder e g) (fun a ↦ ((b, w a.1), v a.2)) := by
  have tags : (serial e w).map (b, ·) = serial e (fun a ↦ (b, w a)) := by
    simp only [serial, List.map_ofFn] <;> rfl
  rw [tagRows, pairs, tags, serial_block e g (fun a ↦ (b, w a)) v]

variable {X P : Type} [DecidableEq X] {m t k : ℕ} (S : Finset (Finset X))
  (f : Finset X ≃ Fin m) (p : ↥S ≃ Fin t) (x y z : P ≃ Fin k)
  (u : Finset X → SubsetLabel) (v : P → SubsetLabel)

def tableData : LabelTables :=
  ((serial f u, serial p (fun b ↦ u b.val)), serial x v, serial y v, serial z v)

def branchLabel : TableRows (Finset X) ↥S P → TableLabel
  | .inl (.inl q) => ((0, u q.1), v q.2)
  | .inl (.inr q) => ((1, u q.1), v q.2)
  | .inr q => ((2, u q.1.val), v q.2)

omit [DecidableEq X] in
theorem fromRows_eq :
    fromRows (tableData S f p x y z u v) = serial (tableOrder f p x y z) (branchLabel S u v) := by
  simp only [fromRows, tableData, tagRows_serial, tableOrder, branchOrder, serial_joined] <;> rfl

omit [DecidableEq X] in
theorem toRows_eq :
    toRows (tableData S f p x y z u v) =
      serial (blockOrder x (tripleOrder f p)) (fun b ↦ (v b.1, sourceLabel S u b.2)) := by
  simp only [toRows, tableData, pairs, rowInputs_serial S f p u,
    serial_block x (tripleOrder f p) v (sourceLabel S u)]

end Front
