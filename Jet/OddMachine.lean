import Jet.WordTypes
import Jet.PointWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.BitString.ListParity

/-! The odd branch reads each query from a block of input bits. It evaluates the same
bundle on every query, takes the dot product with the rest of the block and returns
the XOR of all the results. No field operations are needed on this path. -/

namespace Jet.Chain

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private def oddBlocks (u w s M : ℕ) (word : List Bool) : Words :=
  chunks (Odd.reps w s M) (u * w + w) (word.take (Odd.reps w s M * (u * w + w)))

/-- The circuit inputs, in the order of the blocks. -/
def oddQueries (u w s M : ℕ) (word : List Bool) : Words :=
  (oddBlocks u w s M word).map (List.take (u * w))

/-- The same queries split into coordinate words for the verifier. -/
def oddVecs (u w s M : ℕ) (word : List Bool) : Bundles :=
  (oddQueries u w s M word).map (chunks u w)

private def oddBit (codec : CircuitCodec) (u w : ℕ) (Z : Words) (y : List Bool) : Bool :=
  listDot (codec.evalBundle (Z, y.take (u * w))) (y.drop (u * w))

def oddEval (codec : CircuitCodec) (u w s M : ℕ) (word : List Bool) (Z : Words) : Bool :=
  ((oddBlocks u w s M word).map (oddBit codec u w Z)).foldl Bool.xor false

def oddMachine (codec : CircuitCodec) (u w s M : ℕ) (word : List Bool) (Z : Words) :
    Words × Bool :=
  (oddQueries u w s M word, oddEval codec u w s M word Z)

section Time

variable {α : Type} {enc : α ↪ List Bool} {u w s M : α → ℕ}
    {word : α → List Bool} {Z : α → Words}

theorem poly_oddReps (hw : ComputableInPolyTime w enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun a ↦ Odd.reps (w a) (s a) (M a)) enc encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const 12) hw) (unary_add' hs (const 1)))
    (unary_add' (unary_log_two.comp (unary_mul' (const 24) hM)) (const 2))

private theorem poly_oddBlocks (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hx : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a ↦ oddBlocks (u a) (w a) (s a) (M a) (word a)) enc encWords := by
  have ht := poly_oddReps hw hs hM
  have hk := unary_add' (unary_mul' hu hw) hw
  exact chunks_poly ht hk (bitsTakeWithInput hx (unary_mul' ht hk))

theorem poly_oddQueries (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hx : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a ↦ oddQueries (u a) (w a) (s a) (M a) (word a)) enc encWords :=
  mapWithInput (f := fun a ↦ List.take (u a * w a)) (poly_oddBlocks hu hw hs hM hx)
    (bitsTakeWithInput (snd enc encBits) ((unary_mul' hu hw).comp (fst enc encBits)))

theorem poly_oddVecs (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hx : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a ↦ oddVecs (u a) (w a) (s a) (M a) (word a)) enc encBundles :=
  mapWithInput (f := fun a ↦ chunks (u a) (w a)) (poly_oddQueries hu hw hs hM hx)
    (chunks_poly (hu.comp (fst enc encBits)) (hw.comp (fst enc encBits)) (snd enc encBits))

theorem poly_oddEval (codec : CircuitCodec) (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hx : ComputableInPolyTime word enc encBits)
    (hZ : ComputableInPolyTime Z enc encWords) :
    ComputableInPolyTime (fun a ↦ oddEval codec (u a) (w a) (s a) (M a) (word a) (Z a))
      enc encBool := by
  have hn := (unary_mul' hu hw).comp (fst enc encBits)
  have hy := snd enc encBits
  have hv := codec.evalBundlePoly.comp
    ((hZ.comp (fst enc encBits)).prod (bitsTakeWithInput hy hn))
  have hbits := mapWithInput (f := fun a ↦ oddBit codec (u a) (w a) (Z a))
    (poly_oddBlocks hu hw hs hM hx) (bitsListDot hv (bitsDropWithInput hy hn))
  exact foldl_of_bounded_growth (encA := encBool) (encL := encList encBool)
    (step := Bool.xor) hbits (const false) bool_xor (growth := 0) (by decide)

theorem poly_oddMachine (codec : CircuitCodec) (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hx : ComputableInPolyTime word enc encBits)
    (hZ : ComputableInPolyTime Z enc encWords) :
    ComputableInPolyTime (fun a ↦ oddMachine codec (u a) (w a) (s a) (M a) (word a) (Z a))
      enc (encProd encWords encBool) :=
  (poly_oddQueries hu hw hs hM hx).prod (poly_oddEval codec hu hw hs hM hx hZ)

end Time

private theorem take_ofFn_bits {a b : ℕ} (y : BitString (a + b)) :
    (List.ofFn y).take a = List.ofFn (fun i : Fin a ↦ y (Fin.castAdd b i)) := by
  rw [List.ofFn_add]
  exact List.take_left' List.length_ofFn

private theorem drop_ofFn_bits {a b : ℕ} (y : BitString (a + b)) :
    (List.ofFn y).drop a = List.ofFn (fun i : Fin b ↦ y (Fin.natAdd a i)) := by
  rw [List.ofFn_add]
  exact List.drop_left' List.length_ofFn

private theorem chunks_prefix (r k pad : ℕ) (x : BitString (r * k + pad)) :
    chunks r k ((List.ofFn x).take (r * k)) =
      List.ofFn (fun i : Fin r ↦ List.ofFn (block (k := k) (fun j ↦ x (Fin.castAdd pad j)) i)) := by
  rw [take_ofFn_bits x, chunks, List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  exact listBlock_ofFn (k := k) (fun j ↦ x (Fin.castAdd pad j)) i

private theorem oddBlocks_eq (u w s e pad : ℕ) (x : BitString (oddArity u w s e + pad)) :
    oddBlocks u w s (2 ^ e) (List.ofFn x) =
      List.ofFn (fun i : Fin (Odd.reps w s (2 ^ e)) ↦
        List.ofFn (block (k := u * w + w) (fun j ↦ x (Fin.castAdd pad j)) i)) :=
  chunks_prefix (Odd.reps w s (2 ^ e)) (u * w + w) pad x

variable {V : Type} {u w d : ℕ}

theorem oddQueries_eq (hw : w ≠ 0) (idx : Fin u ≃ V) (s e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) :
    oddQueries u w s (2 ^ e) (List.ofFn x) =
      List.ofFn (fun i ↦ List.ofFn
        (pointBits (BinaryField.equivBits hw).toEquiv (query hw idx s e pad x i ∘ idx))) := by
  rw [oddQueries, oddBlocks_eq u w s e pad x, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let y : BitString (u * w + w) := block (fun j ↦ x (Fin.castAdd pad j)) i
  let a : BitString (u * w) := fun j ↦ y (Fin.castAdd w j)
  let enc := (BinaryField.equivBits hw).toEquiv
  have h : query hw idx s e pad x i ∘ idx = (pointEquiv enc).symm a := by
    change ((pointEquiv enc).symm a ∘ idx.symm) ∘ idx = _
    funext j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [h, pointBits_pointEquiv_symm]
  exact take_ofFn_bits y

theorem oddVecs_eq (hw : w ≠ 0) (idx : Fin u ≃ V) (s e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) :
    oddVecs u w s (2 ^ e) (List.ofFn x) =
      List.ofFn (fun i ↦ vec hw idx (query hw idx s e pad x i)) := by
  rw [oddVecs, oddQueries, oddBlocks_eq u w s e pad x, List.map_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let y : BitString (u * w + w) := block (fun j ↦ x (Fin.castAdd pad j)) i
  change chunks u w ((List.ofFn y).take (u * w)) = _
  rw [take_ofFn_bits y]
  exact chunks_ofFn_idx hw idx _

theorem oddVecs_forall (hw : w ≠ 0) (idx : Fin u ≃ V) (s e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) (test : Words → Prop) :
    (∀ y ∈ oddVecs u w s (2 ^ e) (List.ofFn x), test y) ↔
      ∀ i, test (vec hw idx (query hw idx s e pad x i)) := by
  rw [oddVecs_eq hw idx s e pad x]
  constructor
  · exact fun h i ↦ h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact h i

variable {codec : CircuitCodec} {hw : w ≠ 0} {idx : Fin u ≃ V}
    {P : Fn V (BinaryField w)} {Z : Words}

private theorem oddBit_eq (hZ : codec.Represents hw idx P d Z) (y : BitString (u * w + w)) :
    oddBit codec u w Z (List.ofFn y) = Odd.g0 hw (pull idx P) y := by
  rw [oddBit, take_ofFn_bits y, drop_ofFn_bits y, hZ.2, listDot_ofFn]
  rfl

private theorem xor_fold {n : ℕ} (y : BitString n) :
    (List.ofFn y).foldl Bool.xor false = parity n y := by
  change (List.ofFn y).foldl (· + ·) 0 = parityOn Finset.univ y
  rw [← List.sum_eq_foldl, ← wordParity_eq_sum, wordParity_ofFn]

theorem oddEval_eq (hZ : codec.Represents hw idx P d Z) (s e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) :
    oddEval codec u w s (2 ^ e) (List.ofFn x) Z = oddOutput hw idx s e pad P x := by
  rw [oddEval, oddBlocks_eq u w s e pad x, List.map_ofFn, xor_fold]
  unfold oddOutput padded Odd.amp Cslib.Circuits.Boolean.xorPower
  apply congrArg (parity (Odd.reps w s (2 ^ e)))
  funext i
  exact oddBit_eq hZ (block (fun j ↦ x (Fin.castAdd pad j)) i)

theorem oddMachine_eq (hZ : codec.Represents hw idx P d Z) (s e pad : ℕ)
    (x : BitString (oddArity u w s e + pad)) :
    oddMachine codec u w s (2 ^ e) (List.ofFn x) Z =
      (List.ofFn (fun i ↦ List.ofFn
        (pointBits (BinaryField.equivBits hw).toEquiv (query hw idx s e pad x i ∘ idx))),
       oddOutput hw idx s e pad P x) := by
  rw [oddMachine, oddQueries_eq hw idx s e pad x, oddEval_eq hZ s e pad x]

end Jet.Chain
