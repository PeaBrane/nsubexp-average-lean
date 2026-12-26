import Jet.WordTypes

/-! # Checking a fixed tuple of circuit bundles for claims at stages zero through m -/

namespace Jet.Chain

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Retrieve one bundle by unary index, returning the empty bundle out of bounds. -/
theorem getBundlePoly {α : Type} {enc : α ↪ List Bool} {Z : α → Bundles} {j : α → ℕ}
    (hZ : ComputableInPolyTime Z enc encBundles) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x ↦ (Z x).getD (j x) []) enc encWords :=
  listGetDWithInput hZ hj []

namespace CircuitCodec

/-- Check every bundle including the one used for the terminal claim. -/
def okTuple (c : CircuitCodec) (u w d m : ℕ) (Z : Bundles) : Bool :=
  decide (Z.length = m + 1) && (List.range (m + 1)).all fun j ↦
    c.okBundle (((u * w, d), w), Z.getD j [])

/-- The same tuple supplies the claims for all possible challenges. -/
def RepresentsTuple (c : CircuitCodec) {w u : ℕ} {V : Type} (hw : w ≠ 0) (idx : Fin u ≃ V)
    (claim : ℕ → Fn V (BinaryField w)) (d m : ℕ) (Z : Bundles) : Prop :=
  Z.length = m + 1 ∧ ∀ j ≤ m, c.Represents hw idx (claim j) d (Z.getD j [])

theorem okTuplePoly (c : CircuitCodec) {α : Type} {enc : α ↪ List Bool}
    {u w d m : α → ℕ} {Z : α → Bundles}
    (hu : ComputableInPolyTime u enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hZ : ComputableInPolyTime Z enc encBundles) :
    ComputableInPolyTime (fun x ↦ c.okTuple (u x) (w x) (d x) (m x) (Z x)) enc encBool := by
  have count := unary_add' hm (const 1)
  have len := (length_list' hZ).decide_eq' count
  have p := fst enc encUnary
  have j := snd enc encUnary
  have params := ((unary_mul' hu hw).prod hd).prod hw
  have batch := allWithInput
    (test := fun x i ↦ c.okBundle (((u x * w x, d x), w x), (Z x).getD i []))
    (range.comp count)
    (c.okBundlePoly.comp ((params.comp p).prod (getBundlePoly (hZ.comp p) j)))
  exact bool_and' len batch

variable {c : CircuitCodec} {u w d m : ℕ} {V : Type} {Z : Bundles}

theorem okTuple_iff :
    c.okTuple u w d m Z = true ↔
      Z.length = m + 1 ∧ ∀ j ≤ m, c.okBundle (((u * w, d), w), Z.getD j []) = true := by
  simp only [okTuple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff]

theorem RepresentsTuple.ok {hw : w ≠ 0} {idx : Fin u ≃ V} {claim : ℕ → Fn V (BinaryField w)}
    (h : c.RepresentsTuple hw idx claim d m Z) : c.okTuple u w d m Z = true :=
  okTuple_iff.mpr ⟨h.1, fun j hj ↦ (h.2 j hj).1⟩

theorem RepresentsTuple.localDepth {hw : w ≠ 0} {idx : Fin u ≃ V}
    {claim : ℕ → Fn V (BinaryField w)} (h : c.RepresentsTuple hw idx claim d m Z) :
    ∀ j ≤ m, LocalDepth hw (claim j) d :=
  fun j hj ↦ soundBundle (h.2 j hj)

/-- Extract a single sequence of local functions from the accepted tuple. -/
theorem exists_of_okTuple (hw : w ≠ 0) (idx : Fin u ≃ V) (ok : c.okTuple u w d m Z = true) :
    ∃ claim, c.RepresentsTuple hw idx claim d m Z ∧ ∀ j ≤ m, LocalDepth hw (claim j) d := by
  obtain ⟨len, checked⟩ := okTuple_iff.mp ok
  choose values rep _low using fun i : Fin (m + 1) ↦
    exists_of_checked hw idx (checked i (Nat.le_of_lt_succ i.isLt))
  let claim (j : ℕ) := if hj : j ≤ m then values ⟨j, Nat.lt_succ_of_le hj⟩ else values 0
  have valid : c.RepresentsTuple hw idx claim d m Z := by
    refine ⟨len, fun j hj ↦ ?_⟩
    simp only [claim, dif_pos hj]
    exact rep ⟨j, Nat.lt_succ_of_le hj⟩
  exact ⟨claim, valid, valid.localDepth⟩

/-- Frame one short bundle for each stage, charging both levels of list delimiters. -/
theorem completeTuple (c : CircuitCodec) {hw : w ≠ 0} (idx : Fin u ≃ V)
    {claim : ℕ → Fn V (BinaryField w)} (shallow : ∀ j ≤ m, LocalDepth hw (claim j) d) :
    ∃ Z, c.okTuple u w d m Z = true ∧ c.RepresentsTuple hw idx claim d m Z ∧
      (encBundles Z).length ≤ (m + 1) * (2 * (w * (2 * (u * w + 2 ^ d + 2) ^ c.C + 1)) + 1) := by
  choose zs valid _wordLengths small using fun i : Fin (m + 1) ↦
    c.completeBundle idx (shallow i (Nat.le_of_lt_succ i.isLt))
  have rep : c.RepresentsTuple hw idx claim d m (List.ofFn zs) := by
    refine ⟨List.length_ofFn, fun j hj ↦ ?_⟩
    rw [List.getD_ofFn_of_lt zs (Nat.lt_succ_of_le hj) []]
    exact valid ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨List.ofFn zs, rep.ok, rep, ?_⟩
  have size : ∀ z ∈ List.ofFn zs,
      (encWords z).length ≤ w * (2 * (u * w + 2 ^ d + 2) ^ c.C + 1) := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact small i
  simpa only [List.length_ofFn] using length_encList_le encWords (List.ofFn zs) size

end CircuitCodec

end Jet.Chain
