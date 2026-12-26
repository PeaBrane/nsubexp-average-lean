import Front.Stride

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

def passStrides (m : Metadata) := strides (Nat.log 2 m.1.1 / 64) (2 ^ freeBits m.1.1)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem passStrides_time : ComputableInPolyTime passStrides encMeta (encList encNat) := by
  have p : ComputableInPolyTime (fun m : Metadata ↦ m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have depth := (unary_div_const 64).comp (unary_log_two.comp p)
  have stride : ComputableInPolyTime (fun t : ℕ × ℕ ↦ 2 ^ t.2 * t.1)
      (encProd encNat encUnary) encNat :=
    binary_mul' (binary_two_pow.comp (snd encNat encUnary)) (fst encNat encUnary)
  exact ComputableInPolyTime.mapWith stride (binary_two_pow.comp freeBits_time)
    (ComputableInPolyTime.range.comp depth)

private theorem passStrides_narrow :
    Narrow tableWidth (fun v ↦ (encList encNat (passStrides v.1)).length) :=
  (meta_fast.poly meta_narrow passStrides_time).2

theorem passStrides_count : Narrow tableWidth (fun v ↦ (passStrides v.1).length) := by
  refine passStrides_narrow.mono fun v ↦ ?_
  rw [Cslib.Encoding.length_encList]
  omega

theorem passStrides_width :
    Narrow tableWidth (fun v ↦ listMax (fun i ↦ (encNat i).length) (passStrides v.1)) := by
  refine passStrides_narrow.mono fun v ↦ ?_
  apply listMax_le
  intro i hi
  refine le_trans ?_ (length_encList_sublist encNat (List.singleton_sublist.2 hi))
  simp [Cslib.Encoding.length_encList] <;> omega

end Front
