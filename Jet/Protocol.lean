import Jet.Setup
import Jet.TerminalCost

/-! Finite interfaces for the verifier. The language must expose both
branch predicates at encoded lengths, including every eligible suffix.
Neither predicate refers to the true table or to a hardness test. -/

namespace Jet.Chain
open Cslib MCSP Cslib.Complexity.DepthPreservingBFNW.Internal
open Cslib.Complexity

def arity (q : PrenexCNF) := (names q.rounds).length + 1 + q.matrix.length

def index (q : PrenexCNF) : Fin (arity q) ≃ Coord q := finSumFinEquiv.symm

theorem arity_le (q : PrenexCNF) : arity q ≤ (stages q).length := by
  rw [arity,names_length,stages_length]
  exact Nat.le_add_right _ _

theorem last_local {w d s : ℕ} (hw : w ≠ 0) (q : PrenexCNF)
    (len : (stages q).length ≤ s) (ok : ∀ m ≤ s, 6 * bitsCost w + parityCost m ≤ d) :
    LocalDepth hw (last q) d := by
  have short : q.matrix.length ≤ s := le_trans (by unfold arity; omega : q.matrix.length ≤ arity q)
    ((arity_le q).trans len)
  intro n a x hx
  apply (terminal_local hw (padCNF (code q.rounds) q.matrix) x hx).mono
  simp only [Fintype.card_fin]
  exact Nat.add_le_add_right (ok _ short) _

def TableSpec (r : List Bool → PrenexCNF) (b s w : ℕ) (T : List Bool) :=
  T.length = 2^(3*(b+1)) ∧ ¬Easy (tableFunction (3*(b+1)) T) b ∧
    ∀ z : List Bool, z.length = 3*(b+1) →
      let q := r (paddedAddress b z)
      (stages q).length ≤ s ∧
      Bounded (last q : Fn (Coord q) (BinaryField w)) s (stages q) ∧
      (tableValue T z = true ↔ gate q = true ∧
        run (last q : Fn (Coord q) (BinaryField w)) (stages q) (embed (fun _ => false)) = 1)

def Slices (L : _root_.Complexity.Lang) (W : Tester) (r : List Bool → PrenexCNF)
    (h a b d K : ℕ) {w s : ℕ} (hw : w ≠ 0) (sites : Fin (s+1) ↪ BinaryField w) : Prop :=
  (∃ pad, let n := bfnwNg (3*(b+1)) (2^(b / K)) + pad
          h ≤ n ∧ logSize n ≤ K*a ∧
          ∀ x : BitString n, List.ofFn x ∈ L ↔ EvenAccept W h d hw sites r b (b/K) pad x) ∧
  (∀ z : List Bool, z.length = 3*(b+1) →
    let q := r (paddedAddress b z)
    ∀ m < (stages q).length, ∃ pad,
      let n := oddArity (arity q) w s (d/K) + pad
      h ≤ n ∧ logSize n ≤ K*b ∧
        ∀ x : BitString n, List.ofFn x ∈ L ↔
          OddAccept W h d hw sites (index q) (last q) (stages q) m (d/K) pad x)

theorem slice_eq {L : _root_.Complexity.Lang} {n : ℕ} {f : BooleanFunction n}
    (eq : ∀ x, List.ofFn x ∈ L ↔ f x = true) : slice L n = binaryPredictor f := by
  classical
  funext x
  simp only [slice,binaryPredictor,_root_.Complexity.atLength,decide_eq_true_eq,eq]

end Jet.Chain
