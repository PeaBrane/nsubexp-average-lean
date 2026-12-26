import Jet.Reindex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-! Coding the bits of one local field claim by a list of checked Boolean circuits. -/

namespace Jet.Chain

open Cslib Turing.MultiTapeTM

/-- One uniform circuit checker and evaluator, with a fixed exponent across all arities and depths. -/
structure CircuitCodec where
  ok : (ℕ × ℕ) × List Bool → Bool
  eval : List Bool × List Bool → Bool
  okPoly : ComputableInPolyTime ok (encProd (encProd encUnary encUnary) encBits) encBool
  evalPoly : ComputableInPolyTime eval (encProd encBits encBits) encBool
  C : ℕ
  sound : ∀ {n d : ℕ} {z : List Bool}, ok ((n, d), z) = true →
    Easy (fun x : BitString n ↦ eval (z, List.ofFn x)) d
  complete : ∀ {n d : ℕ} {f : BooleanFunction n}, Easy f d →
    ∃ z : List Bool, ok ((n, d), z) = true ∧ z.length ≤ (n + 2 ^ d + 2) ^ C ∧
      ∀ x, eval (z, List.ofFn x) = f x

variable {u w d : ℕ} {V : Type} {hw : w ≠ 0} {f : Fn V (BinaryField w)}

theorem localDepth_iff_shallow (idx : Fin u ≃ V) :
    LocalDepth hw f d ↔ Odd.Shallow hw (pull idx f) d :=
  ⟨fun h ↦ shallow_of_local idx h, fun h ↦ local_of_shallow idx h⟩

namespace CircuitCodec

/-- The parameters are the input arity and depth of each circuit and the output width. -/
def okBundle (c : CircuitCodec) (p : ((ℕ × ℕ) × ℕ) × List (List Bool)) : Bool :=
  decide (p.2.length = p.1.2) && p.2.all fun z ↦ c.ok (p.1.1, z)

def evalBundle (c : CircuitCodec) (p : List (List Bool) × List Bool) : List Bool :=
  p.1.map fun z ↦ c.eval (z, p.2)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem okBundlePoly (c : CircuitCodec) :
    ComputableInPolyTime c.okBundle
      (encProd (encProd (encProd encUnary encUnary) encUnary) (encList encBits)) encBool := by
  let params := encProd (encProd encUnary encUnary) encUnary
  let input := encProd params (encList encBits)
  have metaData := fst params (encList encBits)
  have entries := snd params (encList encBits)
  have len := (length_list' entries).decide_eq' metaData.snd'
  have checked := allWithInput
    (test := fun (p : ((ℕ × ℕ) × ℕ) × List (List Bool)) z ↦ c.ok (p.1.1, z)) entries
    (c.okPoly.comp ((metaData.fst'.comp (fst input encBits)).prod (snd input encBits)))
  exact bool_and.comp (len.prod checked)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem evalBundlePoly (c : CircuitCodec) :
    ComputableInPolyTime c.evalBundle (encProd (encList encBits) encBits) encBits := by
  let input := encProd (encList encBits) encBits
  exact mapToBitsWithInput
    (f := fun (p : List (List Bool) × List Bool) z ↦ c.eval (z, p.2))
    (fst (encList encBits) encBits)
    (c.evalPoly.comp ((snd input encBits).prod (fst input encBits).snd'))

theorem okBundle_iff {c : CircuitCodec} {n : ℕ} {Z : List (List Bool)} :
    c.okBundle (((n, d), w), Z) = true ↔
      Z.length = w ∧ ∀ z ∈ Z, c.ok ((n, d), z) = true := by
  simp only [okBundle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

/-- Every evaluation uses the same checked bundle, with one entry per output bit. -/
def Represents (c : CircuitCodec) (hw : w ≠ 0) (idx : Fin u ≃ V)
    (f : Fn V (BinaryField w)) (d : ℕ) (Z : List (List Bool)) : Prop :=
  c.okBundle (((u * w, d), w), Z) = true ∧
    ∀ x : BitString (u * w), c.evalBundle (Z, List.ofFn x) =
      List.ofFn (fun j ↦ Odd.outputBit hw (pull idx f) j x)

theorem represents_ofFn_iff {c : CircuitCodec} {idx : Fin u ≃ V} {zs : Fin w → List Bool} :
    c.Represents hw idx f d (List.ofFn zs) ↔
      (∀ j, c.ok ((u * w, d), zs j) = true) ∧
      ∀ x j, c.eval (zs j, List.ofFn x) = Odd.outputBit hw (pull idx f) j x := by
  rw [Represents, okBundle_iff]
  constructor
  · rintro ⟨⟨_, checked⟩, output⟩
    refine ⟨fun j ↦ checked (zs j) (List.mem_ofFn.mpr ⟨j, rfl⟩), fun x j ↦ ?_⟩
    have h := output x
    rw [evalBundle, List.map_ofFn] at h
    exact congrFun (List.ofFn_injective h) j
  · rintro ⟨checked, output⟩
    refine ⟨⟨List.length_ofFn, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      exact checked j
    · intro x
      rw [evalBundle, List.map_ofFn]
      exact congrArg List.ofFn (funext fun j ↦ output x j)

private theorem indexed {Z : List (List Bool)} (h : Z.length = w) :
    ∃ zs : Fin w → List Bool, List.ofFn zs = Z := by
  subst w
  exact ⟨Z.get, List.ofFn_get Z⟩

theorem soundBundle {c : CircuitCodec} {idx : Fin u ≃ V} {Z : List (List Bool)}
    (h : c.Represents hw idx f d Z) : LocalDepth hw f d := by
  obtain ⟨zs, rfl⟩ := indexed (okBundle_iff.mp h.1).1
  obtain ⟨checked, output⟩ := represents_ofFn_iff.mp h
  apply local_of_shallow idx
  intro j
  have eq : (fun x : BitString (u * w) ↦ c.eval (zs j, List.ofFn x)) =
      Odd.outputBit hw (pull idx f) j := funext fun x ↦ output x j
  rw [← eq]
  exact c.sound (checked j)

/-- The framed list length includes the cost of delimiting all certificate strings. -/
theorem completeBundle (c : CircuitCodec) (idx : Fin u ≃ V) (h : LocalDepth hw f d) :
    ∃ Z, c.Represents hw idx f d Z ∧
      (∀ z ∈ Z, z.length ≤ (u * w + 2 ^ d + 2) ^ c.C) ∧
      (encList encBits Z).length ≤ w * (2 * (u * w + 2 ^ d + 2) ^ c.C + 1) := by
  have easy := shallow_of_local idx h
  choose zs checked small output using fun j ↦ c.complete (easy j)
  have size : ∀ z ∈ List.ofFn zs, z.length ≤ (u * w + 2 ^ d + 2) ^ c.C := by
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact small j
  refine ⟨List.ofFn zs, represents_ofFn_iff.mpr ⟨checked, fun x j ↦ output j x⟩, size, ?_⟩
  simpa only [List.length_ofFn] using length_encList_le encBits (List.ofFn zs)
    (b := (u * w + 2 ^ d + 2) ^ c.C) (fun z hz ↦ size z hz)

theorem localDepth_iff_bundle (c : CircuitCodec) (idx : Fin u ≃ V) :
    LocalDepth hw f d ↔ ∃ Z, c.Represents hw idx f d Z := by
  constructor
  · intro h
    obtain ⟨Z, valid, _⟩ := c.completeBundle idx h
    exact ⟨Z, valid⟩
  · rintro ⟨Z, valid⟩
    exact soundBundle valid

/-- Checking the strings suffices to extract one local claim for all later queries. -/
theorem exists_of_checked {c : CircuitCodec} (hw : w ≠ 0) (idx : Fin u ≃ V)
    {Z : List (List Bool)} (ok : c.okBundle (((u * w, d), w), Z) = true) :
    ∃ f : Fn V (BinaryField w), c.Represents hw idx f d Z ∧ LocalDepth hw f d := by
  obtain ⟨zs, rfl⟩ := indexed (okBundle_iff.mp ok).1
  let enc := (BinaryField.equivBits hw).toEquiv
  let values (x : BitString (u * w)) : BitString w :=
    fun j ↦ c.eval (zs j, List.ofFn x)
  let claim : Fn V (BinaryField w) :=
    fun y ↦ enc.symm (values (BitString.pointBits enc (y ∘ idx)))
  have valid : c.Represents hw idx claim d (List.ofFn zs) := by
    apply represents_ofFn_iff.mpr
    refine ⟨fun j ↦ (okBundle_iff.mp ok).2 (zs j) (List.mem_ofFn.mpr ⟨j, rfl⟩), ?_⟩
    intro x j
    let y := (BitString.pointEquiv enc).symm x
    have reindex : (y ∘ idx.symm) ∘ idx = y := by
      funext i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have bits : BitString.pointBits enc y = x := BitString.pointBits_pointEquiv_symm enc x
    change values x j =
      enc (enc.symm (values (BitString.pointBits enc ((y ∘ idx.symm) ∘ idx)))) j
    rw [reindex, bits, Equiv.apply_symm_apply]
  exact ⟨claim, valid, soundBundle valid⟩

end CircuitCodec
end Jet.Chain
