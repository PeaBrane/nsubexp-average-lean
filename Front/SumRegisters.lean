import Front.WordUpdate

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM SumsOfProducts

/-- Address, number of data bits and the encoded residue. -/
abbrev SumReg := ℕ × ℕ × ℕ
def encSumReg := encProd encNat (encProd encUnary encNat)
def emptyReg : SumReg := (0,0,0)

def addReg (x y : SumReg) : SumReg :=
  (x.1, x.2.1, updateWord x.2.1 (false,true) x.2.2 y.2.2)

def sumStep (xs : List SumReg) (s : ℕ) : List SumReg :=
  xs.map fun x => addReg x (xs.getD (x.1 + s) emptyReg)

def makeRegisters (b n : ℕ) (xs : List ℕ) : List SumReg :=
  (List.range n).map fun i => (i, b, residueWord b (xs.getD i 0))

def sumRegs (b n d : ℕ) (xs : List ℕ) :=
  (strides d 1).foldl sumStep (makeRegisters b n xs)

def sumBits (h : ℕ × ℕ) := h.1 + h.2 + 4 * blockCount h.1 ^ 2 + 4
def sumCount (h : ℕ × ℕ) := h.2 * 2 ^ shaved h.1
def sumDepth (h : ℕ × ℕ) := h.1 + h.2
def sumStrides (h : ℕ × ℕ) := strides (sumDepth h) 1

end Front
