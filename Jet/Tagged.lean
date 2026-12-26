import Jet.UniversalTable
import Jet.LengthCode

/-! A single language. The length encodes the schedule index, branch and,
in the odd branch, an address and a suffix length. -/
namespace Jet.Chain
open Cslib Cslib.Complexity Cslib.Complexity.DepthPreservingBFNW.Internal

def addr (z : List Bool) := (BitString.equivFin z.length z.get).val

def codeBits (c b : ℕ) := 100 * (c+1) * b

def acceptsPadded {a : ℕ} (P : ∀ pad, BitString (a+pad) → Prop) (word : List Bool) :=
  ∃ pad, ∃ x : BitString (a+pad), word = List.ofFn x ∧ P pad x

theorem acceptsPadded_iff {a pad : ℕ} {P : ∀ pad, BitString (a+pad) → Prop}
    {x : BitString (a+pad)} : acceptsPadded P (List.ofFn x) ↔ P pad x := by
  refine ⟨?_,fun ok => ⟨pad,x,rfl,ok⟩⟩
  rintro ⟨j,y,eq,ok⟩
  have size := congrArg List.length eq
  simp only [List.length_ofFn] at size
  obtain rfl : pad = j := Nat.add_left_cancel size
  exact List.ofFn_injective eq ▸ ok

theorem addr_lt (z : List Bool) : addr z < 2^z.length :=
  (BitString.equivFin z.length z.get).isLt

theorem addr_inj {z y : List Bool} (len : z.length = y.length) (eq : addr z = addr y) :
    z = y := by
  have aux : ∀ (n m : ℕ) (u : BitString n) (v : BitString m), n = m →
      (BitString.equivFin n u).val = (BitString.equivFin m v).val →
      List.ofFn u = List.ofFn v := by
    rintro n _ u v rfl h
    exact congrArg List.ofFn ((BitString.equivFin n).injective (Fin.ext h))
  simpa only [List.ofFn_get] using aux _ _ z.get y.get len eq

def evenWord (W : Tester) (r : List Bool → PrenexCNF) (c K h t : ℕ) : List Bool → Prop :=
  let b := sampleBits h t
  acceptsPadded (a := bfnwNg (3*(b+1)) (2^(b/K)))
    (EvenAccept W h (depthCap h t) (fieldWidth_ne c b) (nodes c b) r b (b/K))

def oddWord (W : Tester) (c K h t : ℕ) (q : PrenexCNF) (m : ℕ) : List Bool → Prop :=
  let b := sampleBits h t
  let d := depthCap h t
  acceptsPadded (a := oddArity (arity q) (fieldWidth c b) (2^(c*b)) (d/K))
    (OddAccept W h d (fieldWidth_ne c b) (nodes c b) (index q) (last q) (stages q) m (d/K))

def tagged (W : Tester) (r : List Bool → PrenexCNF) (c K : ℕ) (t : ℕ → ℕ) :
    _root_.Complexity.Lang :=
  {word | ∃ h, K ≤ h ∧ K ≤ t h ∧
    let a := baseBits h (t h)
    let b := sampleBits h (t h)
    (h < 2^a ∧ word.length = evenLength a h ∧ evenWord W r c K h (t h) word) ∨
    (∃ z : List Bool, z.length = 3*(b+1) ∧
      let q := r (paddedAddress b z)
      ∃ m < (stages q).length, oddTag h (addr z) m < 2^codeBits c b ∧
        word.length = oddLength (codeBits c b) h (addr z) m ∧ oddWord W c K h (t h) q m word)}

end Jet.Chain
