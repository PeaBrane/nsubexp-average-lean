import Jet.Explicit

namespace Jet

open Cslib Cslib.Circuits Cslib.Circuits.Boolean MCSP SuccinctVerifier

private theorem drop_address {a b : ℕ} (z : BitString (a + b)) :
    (List.ofFn z).drop a = List.ofFn (z ∘ Fin.natAdd a) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn, Nat.add_sub_cancel_left]
  · intro i _ _
    simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply, Fin.natAdd]

private theorem take_address {a b r : ℕ} (z : BitString (a + b)) (hr : r ≤ a) :
    (List.ofFn z).take r = List.ofFn ((z ∘ Fin.castAdd b) ∘ Fin.castLE hr) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_ofFn, List.length_ofFn, min_eq_left (by omega)]
  · intro i _ _
    simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply, Fin.castAdd,
      Fin.castLE]

private theorem padded_address {m r : ℕ} (y : BitString r) (hr : r ≤ m) :
    List.ofFn y ++ List.replicate (m - r) false =
      List.ofFn (substitute (padSubst r m) y) := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_ofFn, List.length_replicate]
    omega
  · intro i _ _
    by_cases hi : i < r
    · rw [List.getElem_append_left (show i < (List.ofFn y).length by
        simpa only [List.length_ofFn] using hi)]
      simp only [List.getElem_ofFn, substitute, padSubst, hi, ↓reduceDIte, Sum.elim_inl]
    · rw [List.getElem_append_right (show (List.ofFn y).length ≤ i by
        rw [List.length_ofFn]; omega)]
      simp only [List.getElem_ofFn, List.getElem_replicate, substitute, padSubst, hi,
        ↓reduceDIte, Sum.elim_inr, id_eq]

private theorem eval_trace {q m : ℕ} (D : Circuit signature q m)
    (y : BitString q) (w : Wire q D.size) :
    evalOutput (List.ofFn y) D.code.1 w.toNat = D.program.trace interpretation y w := by
  let C : Circuit signature q 1 := ⟨D.program, fun _ => w⟩
  exact (C.eval_eq_evalOutput y 0).symm

private theorem expected_at (S : Front.Source) (x T : List Bool)
    (y : BitString (S.width x)) (n : ℕ) :
    (if n = 0 then
       tableValue T (List.ofFn (y ∘ Fin.castLE (S.rbound x)) ++
         List.replicate (width S x.length - S.r x) false)
     else if n - 1 < S.q x + (S.D x).size then
       evalOutput (List.ofFn (y ∘ Fin.castLE (S.qbound x))) (S.D x).code.1 (n - 1)
     else false) = packedAt S x (assignment S x T) y n := by
  cases n with
  | zero =>
    have hrw : S.r x ≤ width S x.length := (S.rbound x).trans (Nat.le_add_right _ _)
    rw [if_pos rfl, padded_address _ hrw] <;> rfl
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, packedAt]
    by_cases hi : j < S.q x
    · rw [if_pos (show j < S.q x + (S.D x).size by omega), dif_pos hi]
      exact eval_trace (S.D x) (y ∘ Fin.castLE (S.qbound x)) (.input ⟨j, hi⟩)
    rw [dif_neg hi]
    by_cases hg : j - S.q x < (S.D x).size
    · rw [if_pos (show j < S.q x + (S.D x).size by omega), dif_pos hg]
      have h := eval_trace (S.D x) (y ∘ Fin.castLE (S.qbound x))
        (.gate ⟨j - S.q x, hg⟩)
      rw [Wire.toNat_gate, Fin.val_mk, Nat.add_sub_of_le (Nat.le_of_not_lt hi)] at h
      exact h
    rw [if_neg (show ¬ j < S.q x + (S.D x).size by omega), dif_neg hg]

theorem expected_pack (S : Front.Source) (x T : List Bool)
    (hT : T.length = 2 ^ width S x.length) (z : BitString (width S x.length)) :
    expected S x T (List.ofFn z) = pack S x (assignment S x T) z := by
  let k := tagBits S x.length
  let t := BitString.equivFin k (z ∘ Fin.natAdd (S.width x))
  have htag : BitString.boundedBinaryValue T.length ((List.ofFn z).drop (S.width x)).reverse =
      t.val := by
    have hle : k ≤ width S x.length := Nat.le_add_left k (S.width x)
    erw [drop_address (a := S.width x) (b := k) z, BitString.boundedBinaryValue_eq,
      BitString.binaryValue_reverse_ofFn, hT]
    exact Nat.min_eq_right (t.isLt.le.trans (Nat.pow_le_pow_right (by decide) hle))
  have hq : S.q x ≤ S.width x := S.qbound x
  have hr : S.r x ≤ S.width x := S.rbound x
  have hlen : (S.D x).code.1.length = (S.D x).size := Program.length_code (S.D x).program
  unfold expected
  dsimp only
  erw [ htag, hlen, take_address (a := S.width x) (b := k) z hr,
    take_address (a := S.width x) (b := k) z hq]
  exact expected_at S x T (z ∘ Fin.castAdd k) t.val

end Jet
