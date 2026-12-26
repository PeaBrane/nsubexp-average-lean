import Jet.WordTypes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-! Compute a restriction of one circuit claim to an affine line.
The same list of circuits supplies every queried value. -/
namespace Jet.Chain
open Cslib Turing.MultiTapeTM ComputableInPolyTime

def instruction (ops : Instructions) (j : ℕ) : ℕ × ℕ :=
  ops.getD (ops.length - (j+1)) (0,0)

def readClaim (codec : CircuitCodec) (Z : Bundles) (j : ℕ) (X : Words) : List Bool :=
  codec.evalBundle (Z.getD j [], X.flatten)

def readStep (codec : CircuitCodec) (Z : Bundles) (j i : ℕ) (X : Words)
    (a : List Bool) : List Bool :=
  readClaim codec Z j (X.set i a)

def readLine (codec : CircuitCodec) (w pad s : ℕ) (Z : Bundles) (j i : ℕ)
    (X : Words) (a : List Bool) : List Bool :=
  let sites := siteWords w (s+1)
  polynomialCheck w pad sites (sites.map (readStep codec Z j i X)) a

section Time
variable {I : Type} {enc : I ↪ List Bool} {codec : CircuitCodec}
    {w pad s i j : I → ℕ} {Z : I → Bundles}
    {X : I → Words} {a : I → List Bool} {ops : I → Instructions}

theorem poly_instruction (hops : ComputableInPolyTime ops enc encInstructions)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => instruction (ops x) (j x)) enc (encProd encUnary encUnary) :=
  listGetDWithInput hops (unary_sub' (length_list' hops) (unary_add' hj (const 1))) (0,0)

theorem poly_readClaim (codec : CircuitCodec) (hZ : ComputableInPolyTime Z enc encBundles)
    (hj : ComputableInPolyTime j enc encUnary) (hX : ComputableInPolyTime X enc encWords) :
    ComputableInPolyTime (fun x => readClaim codec (Z x) (j x) (X x)) enc encBits :=
  codec.evalBundlePoly.comp ((listGetDWithInput hZ hj []).prod (bitsFlatten hX))

theorem poly_readStep (codec : CircuitCodec) (hZ : ComputableInPolyTime Z enc encBundles)
    (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hX : ComputableInPolyTime X enc encWords) (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => readStep codec (Z x) (j x) (i x) (X x) (a x)) enc encBits :=
  poly_readClaim codec hZ hj (listSetWithInput encBits hX hi ha)

theorem poly_readLine (codec : CircuitCodec) (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pad enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hZ : ComputableInPolyTime Z enc encBundles)
    (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hX : ComputableInPolyTime X enc encWords) (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => readLine codec (w x) (pad x) (s x) (Z x) (j x)
      (i x) (X x) (a x)) enc encBits := by
  have sites := poly_siteWords hw (unary_add' hs (const 1))
  have h := fst enc encBits
  have hy := mapWithInput (f := fun x => readStep codec (Z x) (j x) (i x) (X x))
    sites (poly_readStep codec (hZ.comp h) (hj.comp h) (hi.comp h) (hX.comp h) (snd enc encBits))
  exact poly_polynomialCheck hw hp sites hy ha

end Time

theorem instruction_eq {V : Type} {u : ℕ} (idx : Fin u ≃ V)
    {ops : List (Stage V)} {j : ℕ} (hj : j < ops.length) :
    instruction (instructions idx ops) j =
    (opCode (stageAt ops j hj).1, (idx.symm (stageAt ops j hj).2).val) := by
  unfold instruction instructions stageAt
  simp only [List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show ops.length - (j+1) < ops.length by omega),
    Option.map_some, Option.getD_some]

end Jet.Chain
