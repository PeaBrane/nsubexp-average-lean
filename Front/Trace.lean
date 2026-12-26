import Front.Local

namespace Front
open Cslib.Circuits

/-- Input and gate equations uniquely determine the integer values of every wire.
No separate constraint on the range of gate values is needed. -/
theorem wire_equations_iff {n m : ℕ} (C : Circuit Boolean.signature n m) (x : Fin n → Bool)
    (v : Wire n C.size → ℤ) :
    ((∀ i, v (.input i) = bitInt (x i)) ∧
      ∀ g, v (.gate g) = wireOp (C.program.lines g).op (v ∘ (C.program.lines g).wires)) ↔
    v = bitInt ∘ C.program.trace Boolean.interpretation x := by
  have hmap : bitInt ∘ C.program.trace Boolean.interpretation x =
      C.program.trace wireOp (bitInt ∘ x) := C.program.map_trace bitIntHom x
  rw [hmap]
  constructor
  · intro h
    have hw : Wire.elim (bitInt ∘ x) (fun g ↦ v (.gate g)) = v := by
      funext w
      cases w with
      | input i => exact (h.1 i).symm
      | gate g => rfl
    have hg : (fun g ↦ v (.gate g)) = C.program.eval wireOp (bitInt ∘ x) := by
      apply C.program.eq_eval_of_forall_lines_eval
      intro g
      rw [Line.eval, hw]
      exact (h.2 g).symm
    rw [Program.trace, ← hg, hw]
  · intro h
    subst v
    exact ⟨fun _ ↦ rfl, fun g ↦ (C.program.lines_eval wireOp (bitInt ∘ x) g).symm⟩

end Front
