import Jet.LineWord
import Jet.WordOp
import Jet.PointWords

/-! A single transition of the word-level suffix verifier. -/
namespace Jet.Chain
open Cslib Turing.MultiTapeTM ComputableInPolyTime

def roundWord (codec : CircuitCodec) (w pad s : ℕ) (Z : Bundles) (ops : Instructions)
    (j : ℕ) (X : Words) (a : List Bool) : Bool :=
  let o := instruction ops j
  let L := readLine codec w pad s Z j o.2 X
  decide (readClaim codec Z (j+1) X = wordOp w pad o.1 (X.getD o.2 [])
    (L (fieldZero w)) (L (fieldOne w))) &&
  decide (L a = readStep codec Z j o.2 X a)

theorem poly_roundWord (codec : CircuitCodec) {I : Type} {enc : I ↪ List Bool}
    {w pad s j : I → ℕ} {Z : I → Bundles} {ops : I → Instructions}
    {X : I → Words} {a : I → List Bool}
    (hw : ComputableInPolyTime w enc encUnary) (hp : ComputableInPolyTime pad enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hZ : ComputableInPolyTime Z enc encBundles)
    (hops : ComputableInPolyTime ops enc encInstructions)
    (hj : ComputableInPolyTime j enc encUnary) (hX : ComputableInPolyTime X enc encWords)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => roundWord codec (w x) (pad x) (s x) (Z x) (ops x) (j x)
      (X x) (a x)) enc encBool := by
  have o := poly_instruction hops hj
  have parent := poly_readClaim codec hZ (unary_add' hj (const 1)) hX
  have left := poly_readLine codec hw hp hs hZ hj o.snd' hX (poly_fieldZero hw)
  have right := poly_readLine codec hw hp hs hZ hj o.snd' hX (poly_fieldOne hw)
  have value := poly_wordOp hw hp o.fst' (listGetDWithInput hX o.snd' []) left right
  have check := poly_readLine codec hw hp hs hZ hj o.snd' hX ha
  have child := poly_readStep codec hZ hj o.snd' hX ha
  exact bool_and.comp ((parent.decide_eq' value).prod (check.decide_eq' child))

variable {codec : CircuitCodec} {V : Type} [DecidableEq V] {u w j d c b pad : ℕ}
    {idx : Fin u ≃ V} {Z : Bundles} {ops : List (Stage V)}

theorem readStep_eq {hw : w ≠ 0} {f : Fn V (BinaryField w)}
    (h : codec.Represents hw idx f d (Z.getD j [])) (hj : j < ops.length)
    (x : Point V (BinaryField w)) (a : BinaryField w) :
    readStep codec Z j (idx.symm (stageAt ops j hj).2).val (vec hw idx x) (fieldWord hw a) =
      fieldWord hw (f (step ops j x a)) := by
  rw [readStep, vec_set, step, dif_pos hj]
  exact h.eval_vec _

theorem readLine_eq {claim : ℕ → Fn V (BinaryField (fieldWidth c b))}
    (hp : 2 ^ fieldWidth c b ≤ pad)
    (h : codec.Represents (fieldWidth_ne c b) idx (claim j) d (Z.getD j []))
    (hj : j < ops.length) (x : Point V (BinaryField (fieldWidth c b)))
    (a : BinaryField (fieldWidth c b)) :
    readLine codec (fieldWidth c b) pad (2^(c*b)) Z j (idx.symm (stageAt ops j hj).2).val
      (vec (fieldWidth_ne c b) idx x) (fieldWord (fieldWidth_ne c b) a) =
      fieldWord (fieldWidth_ne c b) ((atSites (nodes c b) ops claim j x).eval a) := by
  dsimp only [readLine]
  rw [← polynomialCheck_atSites hp, siteWords_eq, List.map_ofFn]
  simp only [Function.comp_def, readStep_eq h hj]

theorem fieldWord_inj (hw : w ≠ 0) (a b : BinaryField w) :
    fieldWord hw a = fieldWord hw b ↔ a = b :=
  (List.ofFn_injective.comp (BinaryField.equivBits hw).injective).eq_iff

theorem roundWord_eq {claim : ℕ → Fn V (BinaryField (fieldWidth c b))}
    (hp : 2 ^ fieldWidth c b ≤ pad)
    (h : codec.Represents (fieldWidth_ne c b) idx (claim j) d (Z.getD j []))
    (h' : codec.Represents (fieldWidth_ne c b) idx (claim (j+1)) d (Z.getD (j+1) []))
    (hj : j < ops.length) (f : Fn V (BinaryField (fieldWidth c b)))
    (x : Point V (BinaryField (fieldWidth c b))) (a : BinaryField (fieldWidth c b)) :
    roundWord codec (fieldWidth c b) pad (2^(c*b)) Z (instructions idx ops) j
      (vec (fieldWidth_ne c b) idx x) (fieldWord (fieldWidth_ne c b) a) = true ↔
      (test f ops claim (atSites (nodes c b) ops claim)).passes j x a := by
  have parent : readClaim codec Z (j+1) (vec (fieldWidth_ne c b) idx x) =
      fieldWord (fieldWidth_ne c b) (claim (j+1) x) := h'.eval_vec x
  simp only [roundWord, instruction_eq idx hj, Bool.and_eq_true, decide_eq_true_eq, parent,
    vec_getD, fieldZero_eq (fieldWidth_ne c b), fieldOne_eq (fieldWidth_ne c b),
    readLine_eq (claim := claim) hp h hj, wordOp_eq (fieldWidth_ne c b) hp,
    readStep_eq h hj, fieldWord_inj]
  simp only [test, SuffixTest.ofLines, op, dif_pos hj]

end Jet.Chain
