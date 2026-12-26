import Jet.WordTypes
import Jet.PointWords
import Jet.WordOp
import Jet.Compile

/-!
# The terminal polynomial on encoded field points

The input places variable coordinates, including the catch-all coordinate, before the clause
selectors. Read three literals per clause using exactly the padding of `padCNF`, multiply
their miss values by the selector, and sum these terms by bitwise parity.
-/

namespace Jet.Chain

open Cslib Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

private def slot (c : Clause ℕ) (i : Fin 3) : Literal ℕ :=
  if i.val < c.length then c.getD i.val (0, false) else c.getD 0 (0, false)

private def literalAt (q : PrenexCNF) (j : ℕ) (i : Fin 3) : Literal ℕ :=
  slot (q.matrix.getD j []) i

private def literalWord (w : ℕ) (q : PrenexCNF) (X : Words) (l : Literal ℕ) : List Bool :=
  let v := X.getD ((names q.rounds).idxOf l.1) []
  if l.2 then wordAdd w (fieldOne w) v else v

private def clauseWord (w pad : ℕ) (q : PrenexCNF) (X : Words) (j : ℕ) : List Bool :=
  let sel := X.getD (2 * q.rounds.length + 1 + j) []
  let f := fun i ↦ literalWord w q X (literalAt q j i)
  wordMul w pad sel (wordMul w pad (f 0) (wordMul w pad (f 1) (f 2)))

/-- Evaluate the terminal polynomial on the encoded point. The extra unary input pays for
the field arithmetic. -/
def lastWord (w pad : ℕ) (q : PrenexCNF) (X : Words) : List Bool :=
  wordAdd w (fieldOne w) (wordSum w ((List.range q.matrix.length).map (clauseWord w pad q X)))

section Semantics

variable {w pad : ℕ}

private theorem slot_eq (c : Clause ℕ) (i : Fin 3) :
    slot c i = (if h : i.val < c.length then List.get c ⟨i.val, h⟩
      else if h : 0 < c.length then List.get c ⟨0, h⟩ else (0, false)) := by
  by_cases hi : i.val < c.length
  · rw [slot, if_pos hi, dif_pos hi, List.getD_eq_getElem _ _ hi, List.get_eq_getElem]
  rw [slot, if_neg hi, dif_neg hi]
  by_cases h : 0 < c.length
  · rw [dif_pos h, List.getD_eq_getElem _ _ h, List.get_eq_getElem]
  rw [dif_neg h, List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

private theorem literalAt_eq (q : PrenexCNF) (j : Clauses q) (i : Fin 3) :
    (code q.rounds (literalAt q j.val i).1, (literalAt q j.val i).2) =
      padCNF (code q.rounds) q.matrix j i := by
  have hj : q.matrix.getD j.val [] = q.matrix.get j := by
    rw [List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]
  rw [literalAt, hj, slot_eq] <;> rfl

private noncomputable def missValue {q : PrenexCNF} (x : Point (Coord q) (BinaryField w))
    (l : Vars q × Bool) : BinaryField w :=
  if l.2 then 1 - x (.inl l.1) else x (.inl l.1)

private noncomputable def clauseValue (q : PrenexCNF) (x : Point (Coord q) (BinaryField w))
    (j : Clauses q) : BinaryField w :=
  x (.inr j) * ∏ i, missValue (q := q) x (padCNF (code q.rounds) q.matrix j i)

private theorem literalWord_eq (hw : w ≠ 0) (q : PrenexCNF) (x : Point (Coord q) (BinaryField w))
    (l : Literal ℕ) :
    literalWord w q (vec hw (index q) x) l =
      fieldWord hw (missValue (q := q) x (code q.rounds l.1, l.2)) := by
  have hv : (vec hw (index q) x).getD ((names q.rounds).idxOf l.1) [] =
      fieldWord hw (x (.inl (code q.rounds l.1))) :=
    vec_getD hw (index q) x (.inl (code q.rounds l.1))
  simp only [literalWord, missValue, hv]
  by_cases h : l.2 = true
  · rw [if_pos h, if_pos h, fieldOne_eq hw, wordAdd_eq hw, CharTwo.sub_eq_add]
  rw [if_neg h, if_neg h]

private theorem clauseWord_eq (hw : w ≠ 0) (hp : 2 ^ w ≤ pad)
    (q : PrenexCNF) (x : Point (Coord q) (BinaryField w)) (j : Clauses q) :
    clauseWord w pad q (vec hw (index q) x) j.val = fieldWord hw (clauseValue q x j) := by
  have hs : (vec hw (index q) x).getD (2 * q.rounds.length + 1 + j.val) [] =
      fieldWord hw (x (.inr j)) := by
    rw [← names_length q.rounds]
    exact vec_getD hw (index q) x (.inr j)
  have hl (i : Fin 3) :
      literalWord w q (vec hw (index q) x) (literalAt q j.val i) =
        fieldWord hw (missValue (q := q) x (padCNF (code q.rounds) q.matrix j i)) := by
    rw [literalWord_eq hw, literalAt_eq]
  simp only [clauseWord, hs, hl, wordMul_eq hw hp, clauseValue, Fin.prod_univ_three, mul_assoc]

/-- This identity holds even on malformed formulas, including empty and overlong clauses.
The separate validity gate determines whether a formula is admissible. -/
theorem lastWord_eq (hw : w ≠ 0) (hp : 2 ^ w ≤ pad) (q : PrenexCNF)
    (x : Point (Coord q) (BinaryField w)) :
    lastWord w pad q (vec hw (index q) x) = fieldWord hw (last q x) := by
  have hmap : (List.range q.matrix.length).map (clauseWord w pad q (vec hw (index q) x)) =
      List.ofFn (fun j : Clauses q ↦ fieldWord hw (clauseValue q x j)) := by
    rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn (funext (clauseWord_eq hw hp q x))
  have hlast : last q x = 1 - ∑ j, clauseValue q x j := rfl
  rw [lastWord, hmap, wordSum_eq hw (clauseValue q x), fieldOne_eq hw, wordAdd_eq hw,
    hlast, CharTwo.sub_eq_add]

end Semantics

section Time

variable {α : Type} {enc : α ↪ List Bool} {w pad j : α → ℕ}
  {q : α → PrenexCNF} {X : α → Words}

private abbrev encLitWord := encProd encNat encBool
private abbrev encClauseWord := encList encLitWord

private theorem poly_matrixWords (hq : ComputableInPolyTime q enc encPrenexCNF) :
    ComputableInPolyTime (fun a ↦ (q a).matrix) enc (encList encClauseWord) :=
  (show ComputableInPolyTime PrenexCNF.matrix encPrenexCNF encCNF by fun_prop).comp hq

private theorem poly_roundWords (hq : ComputableInPolyTime q enc encPrenexCNF) :
    ComputableInPolyTime (fun a ↦ (q a).rounds) enc (encList (encProd encNat encNat)) :=
  (show ComputableInPolyTime PrenexCNF.rounds encPrenexCNF
    (encList (encProd encNat encNat)) by fun_prop).comp hq

private theorem poly_literalAt (hq : ComputableInPolyTime q enc encPrenexCNF)
    (hj : ComputableInPolyTime j enc encUnary) (i : Fin 3) :
    ComputableInPolyTime (fun a ↦ literalAt (q a) (j a) i) enc encLitWord := by
  have hc := listGetDWithInput (poly_matrixWords hq) hj []
  have hn := (length_list encLitWord).comp hc
  exact ite_decide (condition := fun a ↦ i.val < ((q a).matrix.getD (j a) []).length)
    (unary_lt' (const i.val) hn)
    (listGetDWithInput hc (const i.val) (0, false))
    (listGetDWithInput hc (const 0) (0, false))

private theorem poly_literalWord (hw : ComputableInPolyTime w enc encUnary)
    (hq : ComputableInPolyTime q enc encPrenexCNF) (hX : ComputableInPolyTime X enc encWords)
    {l : α → Literal ℕ} (hl : ComputableInPolyTime l enc encLitWord) :
    ComputableInPolyTime (fun a ↦ literalWord (w a) (q a) (X a) (l a)) enc encBits := by
  have hi := code_time.comp ((poly_roundWords hq).prod hl.fst')
  have hv := listGetDWithInput hX hi []
  exact ComputableInPolyTime.ite hl.snd' (poly_wordAdd hw (poly_fieldOne hw) hv) hv

private theorem poly_clauseWord (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) (hq : ComputableInPolyTime q enc encPrenexCNF)
    (hX : ComputableInPolyTime X enc encWords) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ clauseWord (w a) (pad a) (q a) (X a) (j a))
      enc encBits := by
  have hn := (length_list (encProd encNat encNat)).comp (poly_roundWords hq)
  have hi := unary_add' (unary_add' (unary_mul' (const 2) hn) (const 1)) hj
  have hs := listGetDWithInput hX hi []
  have hl (i : Fin 3) := poly_literalWord hw hq hX (poly_literalAt hq hj i)
  exact poly_wordMul hw hp hs (poly_wordMul hw hp (hl 0) (poly_wordMul hw hp (hl 1) (hl 2)))

theorem poly_lastWord (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) (hq : ComputableInPolyTime q enc encPrenexCNF)
    (hX : ComputableInPolyTime X enc encWords) :
    ComputableInPolyTime (fun a ↦ lastWord (w a) (pad a) (q a) (X a)) enc encBits := by
  have hn := (length_list encClauseWord).comp (poly_matrixWords hq)
  have hfst := fst enc encUnary
  have hrows := mapWithInput (f := fun a i ↦ clauseWord (w a) (pad a) (q a) (X a) i)
    (ComputableInPolyTime.range.comp hn)
    (poly_clauseWord (hw.comp hfst) (hp.comp hfst) (hq.comp hfst) (hX.comp hfst) (snd enc encUnary))
  exact poly_wordAdd hw (poly_fieldOne hw) (poly_wordSum hw hrows)

end Time
end Jet.Chain
