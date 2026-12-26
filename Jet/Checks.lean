import Jet.Explicit

namespace Jet
open Cslib Cslib.Circuits Cslib.Circuits.Boolean MCSP SuccinctVerifier

private theorem all_bits_iff (n : ℕ) (f : List Bool → Bool) :
    (BitString.enumList n).all f = true ↔ ∀ z : BitString n, f (List.ofFn z) = true := by
  rw [BitString.enumList_eq_map_ofFn, List.all_eq_true]
  constructor
  · exact fun h z => h _ (List.mem_map.mpr ⟨z, BitString.mem_enum n z, rfl⟩)
  · intro h y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact h z

theorem testClauses_iff (S : Front.Source) (x T : List Bool)
    (hT : T.length = 2 ^ width S x.length) :
    testClauses S x T = true ↔ S.accepts x (assignment S x T) := by
  have hwidth : S.width x ≤ width S x.length := Nat.le_add_right _ (tagBits S x.length)
  have hq : S.q x ≤ width S x.length + 2 :=
    (S.qbound x).trans (hwidth.trans (Nat.le_add_right _ 2))
  have hr : S.r x ≤ width S x.length := (S.rbound x).trans hwidth
  rw [testClauses, hT, Nat.log_pow one_lt_two, min_eq_left hq, all_bits_iff,
    Front.Source.accepts, eval_toCNF_eq_true_iff]
  exact forall_congr' fun z => clauseSatPad_ofFn_iff hr (S.D x) T z

theorem assignment_pack (S : Front.Source) (x T : List Bool)
    (w : (Fin (S.r x) → Bool) → Bool)
    (he : tableFunction (width S x.length) T = pack S x w) :
    assignment S x T = w := by
  rw [assignment, he]
  funext y
  let u := substitute (padSubst (S.r x) (S.width x + tagBits S x.length)) y
  have tag : u ∘ Fin.natAdd (S.width x) = fun _ : Fin (tagBits S x.length) => false := by
    funext i
    have h : ¬ S.width x + i.val < S.r x :=
      Nat.not_lt.mpr ((S.rbound x).trans (Nat.le_add_right _ _))
    simp only [Function.comp_apply, u, substitute, padSubst, Fin.val_natAdd,
      dif_neg h, Sum.elim_inr, id_eq]
  have addr : (u ∘ Fin.castAdd (tagBits S x.length)) ∘ Fin.castLE (S.rbound x) = y := by
    funext i
    change Sum.elim y id (if h : i.val < S.r x then Sum.inl ⟨i.val, h⟩ else Sum.inr false) = y i
    rw [dif_pos i.isLt]
    rfl
  change packedAt S x w (u ∘ Fin.castAdd (tagBits S x.length))
    (BitString.equivFin (tagBits S x.length) (u ∘ Fin.natAdd (S.width x))).val = w y
  rw [tag, BitString.val_equivFin_false, packedAt]
  exact congrArg w addr

theorem entries_iff (S : Front.Source) (x T : List Bool)
    (hT : T.length = 2 ^ width S x.length)
    (he : ∀ z : BitString (width S x.length),
      expected S x T (List.ofFn z) = pack S x (assignment S x T) z) :
    testEntries S x T = true ↔ tableFunction (width S x.length) T = pack S x (assignment S x T) := by
  rw [testEntries, hT, Nat.log_pow one_lt_two, min_eq_left (Nat.le_add_right _ 2),
    all_bits_iff, funext_iff]
  refine forall_congr' fun z => ?_
  change (tableValue T (List.ofFn z) == expected S x T (List.ofFn z)) = true ↔
    tableValue T (List.ofFn z) = pack S x (assignment S x T) z
  rw [beq_iff_eq, he z]

end Jet
