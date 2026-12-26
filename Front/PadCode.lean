import Front.Decoder
import CslibFrontier.Computability.Circuit.Encoding.Combinators

namespace Front

open Cslib.Circuits

private theorem padWire_eq {q p k : ℕ} (h : q ≤ p) (w : Wire q k) :
    Circuit.compCodeWire (Op := Boolean.signature.Op) p ([], List.range q) w.toNat =
      (w.mapInputs (Fin.castLE h)).toNat := by
  rw [← List.map_id (List.range q), Circuit.compCodeWire_range_map]
  cases w with
  | input i => exact if_pos i.isLt
  | gate j =>
    have hj : ¬ q + j.val < q := by omega
    rw [Wire.toNat_gate, if_neg hj]
    change p + (q + j.val - q) = p + j.val
    omega

private theorem padProgram_eq {q p k : ℕ} (h : q ≤ p) (P : Program Boolean.signature q k) :
    P.code.map (fun g ↦
      (g.1, g.2.map (Circuit.compCodeWire (Op := Boolean.signature.Op) p ([], List.range q)))) =
      (P.mapInputs (Fin.castLE h)).code := by
  induction P with
  | empty => rfl
  | gate P line ih =>
    rw [Program.code_gate, List.map_append, ih, Program.mapInputs_gate, Program.code_gate]
    simp only [List.map_cons, List.map_nil, Line.code, List.map_ofFn, Function.comp_def,
      padWire_eq h, Line.mapInputs]

/-- Padding changes the offset of gate numbers and leaves the original input numbers intact. -/
theorem padCode_eq {q p : ℕ} (h : q ≤ p) (C : Circuit Boolean.signature q 1) :
    Circuit.compCode p C.code ([], List.range q) = (C.mapInputs (Fin.castLE h)).code := by
  simp only [Circuit.compCode, Circuit.code, List.nil_append, padProgram_eq h, List.map_ofFn,
    Function.comp_def, padWire_eq h, Circuit.mapInputs]

end Front
