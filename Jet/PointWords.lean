import Jet.WordTypes

/-! Fixed-width word lists for field points, a single coordinate update and circuit inputs. -/

namespace Jet.Chain

open Cslib Cslib.BitString Turing.MultiTapeTM

variable {V : Type} {u w : ℕ}

theorem vec_length (hw : w ≠ 0) (idx : Fin u ≃ V) (x : Point V (BinaryField w)) :
    (vec hw idx x).length = u :=
  List.length_ofFn

theorem vec_getD (hw : w ≠ 0) (idx : Fin u ≃ V) (x : Point V (BinaryField w)) (i : V) :
    (vec hw idx x).getD (idx.symm i).val [] = fieldWord hw (x i) := by
  rw [vec, List.getD_ofFn, Equiv.apply_symm_apply]

theorem vec_set [DecidableEq V] (hw : w ≠ 0) (idx : Fin u ≃ V)
    (x : Point V (BinaryField w)) (i : V) (a : BinaryField w) :
    (vec hw idx x).set (idx.symm i).val (fieldWord hw a) =
      vec hw idx (Function.update x i a) := by
  unfold vec
  rw [List.set_ofFn]
  apply congrArg List.ofFn
  funext j
  by_cases hj : j = idx.symm i
  · subst j
    simp only [Function.update_self, Equiv.apply_symm_apply]
  · have hne : idx j ≠ i := fun eq ↦ hj (idx.injective (eq.trans (idx.apply_symm_apply i).symm))
    rw [Function.update_of_ne hj, Function.update_of_ne hne]

theorem vec_flatten (hw : w ≠ 0) (idx : Fin u ≃ V) (x : Point V (BinaryField w)) :
    (vec hw idx x).flatten =
      List.ofFn (pointBits (BinaryField.equivBits hw).toEquiv (x ∘ idx)) :=
  (ofFn_blocksEquiv_symm fun i ↦ BinaryField.equivBits hw (x (idx i))).symm

theorem CircuitCodec.Represents.eval_vec {c : CircuitCodec} {hw : w ≠ 0} {idx : Fin u ≃ V}
    {f : Fn V (BinaryField w)} {d : ℕ} {Z : Words} (h : c.Represents hw idx f d Z)
    (x : Point V (BinaryField w)) :
    c.evalBundle (Z, (vec hw idx x).flatten) = fieldWord hw (f x) := by
  rw [vec_flatten, h.2, fieldWord]
  apply congrArg List.ofFn
  funext j
  let enc := (BinaryField.equivBits hw).toEquiv
  change enc (f ((pointEquiv enc).symm (pointBits enc (x ∘ idx)) ∘ idx.symm)) j = enc (f x) j
  rw [pointEquiv_symm_pointBits, show (x ∘ idx) ∘ idx.symm = x by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]]

/-- Split a flat circuit input into its first u blocks, each of width at most w. -/
def chunks (u w : ℕ) (y : List Bool) : Words :=
  (List.range u).map (listBlock w y)

theorem chunks_ofFn (hw : w ≠ 0) (y : BitString (u * w)) :
    chunks u w (List.ofFn y) =
      vec hw (Equiv.refl (Fin u)) ((pointEquiv (BinaryField.equivBits hw).toEquiv).symm y) := by
  rw [chunks, List.map_range_eq_ofFn, vec]
  apply congrArg List.ofFn
  funext i
  let enc := (BinaryField.equivBits hw).toEquiv
  change listBlock w (List.ofFn y) i.val = List.ofFn (enc (enc.symm (block y i)))
  rw [listBlock_ofFn y i, Equiv.apply_symm_apply]

theorem chunks_ofFn_idx (hw : w ≠ 0) (idx : Fin u ≃ V) (y : BitString (u * w)) :
    chunks u w (List.ofFn y) =
      vec hw idx ((pointEquiv (BinaryField.equivBits hw).toEquiv).symm y ∘ idx.symm) := by
  rw [chunks_ofFn hw]
  simp only [vec, Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply]

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem chunks_poly {α : Type} {enc : α ↪ List Bool} {count width : α → ℕ}
    {word : α → List Bool} (hu : ComputableInPolyTime count enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary) (hy : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a ↦ chunks (count a) (width a) (word a)) enc encWords := by
  have hp := fst enc encUnary
  have hw' := hw.comp hp
  exact mapWithInput (f := fun a i ↦ listBlock (width a) (word a) i)
    (ComputableInPolyTime.range.comp hu)
    (bitsTakeWithInput (bitsDropWithInput (hy.comp hp) (unary_mul' (snd enc encUnary) hw')) hw')

end Jet.Chain
