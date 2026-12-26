import Jet.WordTypes

/-! Uniform binary-field arithmetic for the verifier and the three instruction codes. -/

namespace Jet.Chain

open Cslib Cslib.BinaryField Polynomial
open Turing.MultiTapeTM ComputableInPolyTime

/-- Coordinatewise XOR at width `w`, including zero summands. -/
def wordSum (w : ℕ) (xs : Words) : List Bool := BitString.listXor w xs

def fieldZero (w : ℕ) : List Bool := wordSum w []

def fieldOne (w : ℕ) : List Bool := wordSum w [[true]]

def wordAdd (w : ℕ) (x y : List Bool) : List Bool := wordSum w [x, y]

/-- Evaluate the linear polynomial with constant coefficient zero and slope `y` at `x`. -/
def wordMul (w pad : ℕ) (x y : List Bool) : List Bool :=
  evalCoefficientWords (checkTail w pad) [[], y] x

/-- Subtraction is addition in the binary field. -/
def wordOp (w pad code : ℕ) (t x y : List Bool) : List Bool :=
  if code == 0 then
    wordAdd w (fieldOne w) (wordMul w pad (wordAdd w (fieldOne w) x) (wordAdd w (fieldOne w) y))
  else if code == 1 then wordMul w pad x y
  else wordAdd w (wordMul w pad (wordAdd w (fieldOne w) t) x) (wordMul w pad t y)

section Semantics

variable {w pad : ℕ} (hw : w ≠ 0)

theorem decode_fieldWord (x : BinaryField w) :
    fieldOfBits (basis hw) (fieldWord hw x) = x := by
  rw [fieldWord, fieldOfBits_ofFn, AddEquiv.symm_apply_apply]

private theorem eq_fieldWord {xs : List Bool} {x : BinaryField w} (len : xs.length = w)
    (ok : fieldOfBits (basis hw) xs = x) : xs = fieldWord hw x :=
  (fieldOfBits_eq_iff_of_length (basis hw) len (show (fieldWord hw x).length = w from
    List.length_ofFn)).mp (ok.trans (decode_fieldWord hw x).symm)

theorem wordSum_decode (xs : Words) :
    wordSum w xs = fieldWord hw (xs.map (fieldOfBits (basis hw))).sum :=
  eq_fieldWord hw (BitString.length_listXor w xs) (fieldOfBits_listXor (basis hw) xs)

theorem wordSum_eq {n : ℕ} (f : Fin n → BinaryField w) :
    wordSum w (List.ofFn fun i ↦ fieldWord hw (f i)) = fieldWord hw (∑ i, f i) := by
  rw [wordSum_decode hw]
  simp only [List.map_ofFn, Function.comp_def, decode_fieldWord, List.sum_ofFn]

theorem fieldZero_eq : fieldZero w = fieldWord hw 0 := by
  rw [fieldZero, wordSum_decode hw, List.map_nil, List.sum_nil]

theorem fieldOne_eq : fieldOne w = fieldWord hw 1 := by
  rw [fieldOne, wordSum_decode hw]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fieldOfBits_one]

theorem wordAdd_eq (x y : BinaryField w) :
    wordAdd w (fieldWord hw x) (fieldWord hw y) = fieldWord hw (x + y) := by
  rw [wordAdd, wordSum_decode hw]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, decode_fieldWord]

private theorem mul_slope {tail : List Bool} (len : tail.length = w)
    (hmod : polyOfBits (tail ++ [true]) = leastIrreducible w) (x y : List Bool) :
    fieldOfBits (basis hw) (evalCoefficientWords tail [[], y] x) =
      fieldOfBits (basis hw) x * fieldOfBits (basis hw) y := by
  subst w
  let e := AdjoinRoot.algEquivOfEq (ZMod 2) _ _ hmod
  have coord (z : List Bool) :
      e (fieldOfBits (modulusBasis tail) z) = fieldOfBits (basis hw) z :=
    map_fieldOfBits_of_canonical_modulus hw hmod z
  have ev : fieldOfBits (modulusBasis tail) (evalCoefficientWords tail [[], y] x) =
      fieldOfBits (modulusBasis tail) x * fieldOfBits (modulusBasis tail) y := by
    refine (fieldOfBits_evalCoefficientWords tail [[], y] x).trans ?_
    simp [ofCoeffList_cons, ofCoeffList_nil]
    exact mul_comm _ _
  rw [← coord (evalCoefficientWords tail [[], y] x), ev, map_mul, coord, coord]

theorem wordMul_eq (hp : 2 ^ w ≤ pad) (x y : BinaryField w) :
    wordMul w pad (fieldWord hw x) (fieldWord hw y) = fieldWord hw (x * y) := by
  obtain ⟨len, hmod⟩ := checkTail_spec hw hp
  apply eq_fieldWord hw
  · rw [wordMul, length_evalCoefficientWords, len]
  · rw [wordMul, mul_slope hw len hmod, decode_fieldWord, decode_fieldWord]

theorem wordOp_eq (hp : 2 ^ w ≤ pad) (o : Op) (t x y : BinaryField w) :
    wordOp w pad (opCode o) (fieldWord hw t) (fieldWord hw x) (fieldWord hw y) =
      fieldWord hw (o.apply t x y) := by
  cases o <;> simp [opCode, wordOp, fieldOne_eq hw, wordAdd_eq hw, wordMul_eq hw hp,
    Cslib.Logic.PL.ArithQBF.Operator.apply, CharTwo.sub_eq_add]

end Semantics

section Time

variable {α : Type} {enc : α ↪ List Bool} {w pad code : α → ℕ}
    {x y t : α → List Bool} {xs : α → Words}

theorem poly_wordSum (hw : ComputableInPolyTime w enc encUnary)
    (hxs : ComputableInPolyTime xs enc encWords) :
    ComputableInPolyTime (fun i ↦ wordSum (w i) (xs i)) enc encBits :=
  bitsXorWithInput hw hxs

theorem poly_fieldZero (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun i ↦ fieldZero (w i)) enc encBits :=
  poly_wordSum hw (const [])

theorem poly_fieldOne (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun i ↦ fieldOne (w i)) enc encBits :=
  poly_wordSum hw (const [[true]])

private theorem poly_pairWords (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun i ↦ [x i, y i]) enc encWords :=
  (cons encBits).comp (hx.prod ((cons encBits).comp (hy.prod (const []))))

theorem poly_wordAdd (hw : ComputableInPolyTime w enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun i ↦ wordAdd (w i) (x i) (y i)) enc encBits :=
  poly_wordSum hw (poly_pairWords hx hy)

theorem poly_wordMul (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun i ↦ wordMul (w i) (pad i) (x i) (y i)) enc encBits :=
  computableInPolyTime_evalCoefficientWords (poly_checkTail hw hp) (poly_pairWords (const []) hy) hx

theorem poly_wordOp (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) (hc : ComputableInPolyTime code enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun i ↦ wordOp (w i) (pad i) (code i) (t i) (x i) (y i))
      enc encBits := by
  have h1 := poly_fieldOne hw
  have hex := poly_wordAdd hw h1 (poly_wordMul hw hp (poly_wordAdd hw h1 hx)
    (poly_wordAdd hw h1 hy))
  have hlin := poly_wordAdd hw (poly_wordMul hw hp (poly_wordAdd hw h1 ht) hx)
    (poly_wordMul hw hp ht hy)
  exact (unary_beq hc (const 0)).ite hex
    ((unary_beq hc (const 1)).ite (poly_wordMul hw hp hx hy) hlin)

end Time

end Jet.Chain
