import Jet.Interpolate
import Jet.UniversalTable
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-! Uniform interpolation of the values supplied to a suffix test, using little-endian
power-basis coordinates. The search for the modulus is charged to an explicit unary pad. -/

namespace Jet.Chain

open Cslib Cslib.BinaryField Polynomial Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-- Bit word used for a single field element in the verifier. -/
noncomputable def fieldWord {w : ℕ} (hw : w ≠ 0) (x : BinaryField w) : List Bool :=
  List.ofFn (equivBits hw x)

theorem mk_fieldWord {w : ℕ} (hw : w ≠ 0) (x : BinaryField w) :
    AdjoinRoot.mk (leastIrreducible w) (polyOfBits (fieldWord hw x)) = x := by
  have hdeg : (polyOfBits (fieldWord hw x)).degree < w := by
    simpa only [fieldWord, List.length_ofFn] using degree_polyOfBits_lt (fieldWord hw x)
  apply (equivBits hw).injective
  funext i
  rw [equivBits_mk hw hdeg i, coeff_polyOfBits, fieldWord, List.getD_ofFn,
    RingEquiv.apply_symm_apply]

/-- The lower coefficients of the first irreducible found below twice the pad. -/
def checkTail (w pad : ℕ) : List Bool :=
  (leastIrreducibleCode (pad * 2) w).bits.take w

theorem checkTail_spec {w pad : ℕ} (hw : w ≠ 0) (hp : 2 ^ w ≤ pad) :
    (checkTail w pad).length = w ∧
    polyOfBits (checkTail w pad ++ [true]) = leastIrreducible w := by
  let code := leastIrreducibleCode (pad * 2) w
  have hc : polyOfCode code = leastIrreducible w :=
    polyOfCode_leastIrreducibleCode hw (by rw [pow_succ]; exact Nat.mul_le_mul_right 2 hp)
  have hn : code ≠ 0 := by
    intro he
    rw [he, polyOfCode_zero] at hc
    exact (irreducible_leastIrreducible w).ne_zero hc.symm
  obtain ⟨heq, hpoly, hlen⟩ := bits_dropLast_polyOfCode_spec hn
  have hl : code.bits.dropLast.length = w := by
    rw [hlen, hc, natDegree_leastIrreducible hw]
  have he : checkTail w pad = code.bits.dropLast := by
    change code.bits.take w = code.bits.dropLast
    exact (congrArg (List.take w) heq).trans (List.take_left' hl)
  rw [he]
  exact ⟨hl, hpoly.trans hc⟩

/-- Interpolate any supplied samples and evaluate the resulting polynomial. -/
def polynomialCheck (w pad : ℕ) (xs ys : List (List Bool)) (z : List Bool) : List Bool :=
  let tail := checkTail w pad
  evalCoefficientWords tail (interpolateWords tail xs ys) z

/-- Enumerate a prefix by binary index without listing the rest of the field. -/
def siteWords (w count : ℕ) : List (List Bool) :=
  (List.range count).map (BitString.lowBits w)

section Time

variable {I : Type} {enc : I ↪ List Bool} {w pad count : I → ℕ}
    {xs ys : I → List (List Bool)} {z : I → List Bool}

theorem poly_checkTail (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) :
    ComputableInPolyTime (fun i ↦ checkTail (w i) (pad i)) enc encBits := by
  have hc := computableInPolyTime_leastIrreducibleCode.comp ((unary_mul' hp (const 2)).prod hw)
  exact bitsTakeWithInput (computableInPolyTime_bits_unary.comp hc) hw

theorem poly_polynomialCheck (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary)
    (hx : ComputableInPolyTime xs enc (encList encBits))
    (hy : ComputableInPolyTime ys enc (encList encBits))
    (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun i ↦ polynomialCheck (w i) (pad i) (xs i) (ys i) (z i))
      enc encBits := by
  have ht := poly_checkTail hw hp
  exact computableInPolyTime_evalCoefficientWords ht
    (computableInPolyTime_interpolateWords ht hx hy) hz

theorem poly_siteWords (hw : ComputableInPolyTime w enc encUnary)
    (hn : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun i ↦ siteWords (w i) (count i)) enc (encList encBits) :=
  mapWithInput (f := fun i j ↦ BitString.lowBits (w i) j) (range_binary' hn)
    (bitsLow (hw.comp (fst enc encNat)) (snd enc encNat))

end Time

-- Abstracting over the modulus lets the quotient and its field structure move together.
private theorem interpolation_words {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (tail : List Bool) (hp : polyOfBits (tail ++ [true]) = p)
    (word : AdjoinRoot p → List Bool) (len : ∀ x, (word x).length = tail.length)
    (dec : ∀ x, AdjoinRoot.mk p (polyOfBits (word x)) = x)
    {n : ℕ} (sites : Fin n ↪ AdjoinRoot p) (values : Fin n → AdjoinRoot p) (a : AdjoinRoot p) :
    evalCoefficientWords tail
      (interpolateWords tail (List.ofFn fun i ↦ word (sites i))
        (List.ofFn fun i ↦ word (values i))) (word a) =
      word ((Lagrange.interpolate univ sites values).eval a) := by
  subst p
  let decode := fieldOfBits (modulusBasis tail)
  have ok (x) : decode (word x) = x :=
    (fieldOfBits_modulusBasis_of_length_le tail _ (len x).le).trans (dec x)
  let xs := List.ofFn fun i ↦ word (sites i)
  let ys := List.ofFn fun i ↦ word (values i)
  let P := ofCoeffList ((interpolateWords tail xs ys).map decode)
  have hxs : xs.length = n := List.length_ofFn
  have hx (i : Fin xs.length) : decode (xs.getD i []) = sites (i.cast hxs) := by
    unfold xs
    have hi : i.val < n := i.isLt.trans_eq hxs
    exact (congrArg decode (List.getD_ofFn_of_lt (fun i ↦ word (sites i)) hi [])).trans
      (ok (sites (i.cast hxs)))
  have inj : Function.Injective (fun i : Fin xs.length ↦ decode (xs.getD i [])) := by
    intro i j h
    exact Fin.cast_injective hxs (sites.injective ((hx i).symm.trans (h.trans (hx j))))
  have hval (i : Fin n) : P.eval (sites i) = values i := by
    have he : P.eval (decode (xs.getD i [])) = decode (ys.getD i []) :=
      eval_interpolateWords tail xs ys inj (i.cast hxs.symm)
    unfold xs ys at he
    rw [List.getD_ofFn, List.getD_ofFn, ok, ok] at he
    exact he
  have hdeg : P.degree < #(univ : Finset (Fin n)) := by
    rw [card_univ, Fintype.card_fin, ← hxs]
    exact degree_interpolateWords_lt tail xs ys
  have heq : P = Lagrange.interpolate univ sites values := by
    refine (Lagrange.eq_interpolate sites.injective.injOn hdeg).trans ?_
    exact congrArg (fun f ↦ Lagrange.interpolate univ sites f) (funext hval)
  apply (fieldOfBits_eq_iff_of_length (modulusBasis tail)
    (length_evalCoefficientWords tail (interpolateWords tail xs ys) (word a))
    (len ((Lagrange.interpolate univ sites values).eval a))).mp
  change decode (evalCoefficientWords tail (interpolateWords tail xs ys) (word a)) =
    decode (word ((Lagrange.interpolate univ sites values).eval a))
  exact (fieldOfBits_evalCoefficientWords tail (interpolateWords tail xs ys) (word a)).trans
    (show P.eval (decode (word a)) =
      decode (word ((Lagrange.interpolate univ sites values).eval a)) by rw [ok, ok, heq])

/-- Every vector of samples is allowed, including a dishonest one. -/
theorem polynomialCheck_eq {w pad n : ℕ} (hw : w ≠ 0) (hp : 2 ^ w ≤ pad)
    (sites : Fin n ↪ BinaryField w) (values : Fin n → BinaryField w) (a : BinaryField w) :
    polynomialCheck w pad (List.ofFn fun i ↦ fieldWord hw (sites i))
      (List.ofFn fun i ↦ fieldWord hw (values i)) (fieldWord hw a) =
      fieldWord hw ((Lagrange.interpolate univ sites values).eval a) := by
  obtain ⟨len, hmod⟩ := checkTail_spec hw hp
  exact interpolation_words (checkTail w pad) hmod (fieldWord hw)
    (fun x ↦ by rw [fieldWord, List.length_ofFn, len]) (mk_fieldWord hw) sites values a

theorem siteWords_eq (c b : ℕ) :
    siteWords (fieldWidth c b) (2 ^ (c * b) + 1) =
      List.ofFn fun i ↦ fieldWord (fieldWidth_ne c b) (nodes c b i) := by
  apply List.ext_getElem (by simp [siteWords])
  intro i hi hj
  have h : i < 2 ^ (c * b) + 1 := by simpa using hj
  let j : Fin (2 ^ fieldWidth c b) := ⟨i, h.trans_le (sites_fit c b)⟩
  simp only [siteWords, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  change BitString.lowBits (fieldWidth c b) j.val = List.ofFn
    (equivBits (fieldWidth_ne c b)
      ((equivBits (fieldWidth_ne c b)).symm ((BitString.equivFin _).symm j)))
  rw [AddEquiv.apply_symm_apply, BitString.lowBits_eq_ofFn_equivFin_symm]

/-- The polynomial-time evaluator computes the verifier's line at an arbitrary point. -/
theorem polynomialCheck_atSites {c b pad : ℕ} (hp : 2 ^ fieldWidth c b ≤ pad)
    {V : Type} [DecidableEq V] (ops : List (Stage V))
    (claim : ℕ → Fn V (BinaryField (fieldWidth c b))) (j : ℕ)
    (x : Point V (BinaryField (fieldWidth c b))) (a : BinaryField (fieldWidth c b)) :
    polynomialCheck (fieldWidth c b) pad (siteWords (fieldWidth c b) (2 ^ (c * b) + 1))
      (List.ofFn fun i ↦ fieldWord (fieldWidth_ne c b)
        (claim j (step ops j x (nodes c b i)))) (fieldWord (fieldWidth_ne c b) a) =
      fieldWord (fieldWidth_ne c b) ((atSites (nodes c b) ops claim j x).eval a) := by
  rw [siteWords_eq]
  exact polynomialCheck_eq (fieldWidth_ne c b) hp (nodes c b)
    (fun i ↦ claim j (step ops j x (nodes c b i))) a

end Jet.Chain
