import Front.ReplyOffsets
import Front.Passes

/-! A product over K entries separated by 2^freeBits positions. Each pass
doubles the number of factors covered by every complete window. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev SignedCell := ℕ × SignedBit
def encCell := encProd encNat encPairBit
def noCell : SignedCell := (0,false,false)

def timesCell (a b : SignedCell) : SignedCell := (a.1, signedMul a.2 b.2)

def prodStep (xs : List SignedCell) (s : ℕ) : List SignedCell :=
  xs.map fun x => timesCell x (xs.getD (x.1 + s) noCell)

def strides (d F : ℕ) := (List.range d).map fun i => 2^i * F

def multiplyCells (d F : ℕ) (xs : List SignedCell) : List SignedCell :=
  (strides d F).foldl prodStep xs

def indexCells (ys : List SignedBit) : List SignedCell :=
  (List.range ys.length).map fun i => (i, ys.getD i (false,false))

theorem prodStep_fst (xs : List SignedCell) (s : ℕ) :
    (prodStep xs s).map Prod.fst = xs.map Prod.fst := by
  simp [prodStep, timesCell, Function.comp_def]

theorem prodSteps_fst (is : List ℕ) (xs : List SignedCell) :
    (is.foldl prodStep xs).map Prod.fst = xs.map Prod.fst := by
  induction is generalizing xs with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, prodStep_fst]

theorem prodSteps_length (is : List ℕ) (xs : List SignedCell) :
    (is.foldl prodStep xs).length = xs.length := by
  simpa using congrArg List.length (prodSteps_fst is xs)

end Front
