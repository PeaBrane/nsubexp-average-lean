import Front.RawProgram
import Front.VisitRoot

namespace Front
open SumsOfProducts

def extraWidth (p : ℕ) := blockCount p ^ 2
def keyWidthBits (p : ℕ) := 2 + (extraWidth p + extraWidth p)

def fourCode (j : ℕ) : Fin 4 :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else 3

def outputKey (p j : ℕ) : NumberedKey :=
  let q := extraWidth p
  let top := j >>> q
  (fourCode (top >>> q),top % 2^q,j % 2^q)

def outputKeys (p t : ℕ) : NumberedKey × NumberedKey :=
  let w := keyWidthBits p
  let top := t >>> w
  (outputKey p (top % 2^w), outputKey p (t % 2^w))

def outputBits (p t : ℕ) : List Bool :=
  let w := keyWidthBits p
  let x := (t >>> w) >>> w
  (List.range (extraWidth p)).map (fun i => x.testBit i)

def outputWord (p : ℕ) (s : SubsetLabel) (k : ℕ) : List BitSource :=
  let n := coreLen p
  let r := wordLen p - n
  (List.range n).map (fun j => (false,decide (k*n+j ∈ s),0)) ++
    (List.range r).map (fun j => (true,false,k*r+j))

def outputSources (p : ℕ) (s : SubsetLabel) : List BitSource :=
  let k := blockCount p
  let r := wordLen p - coreLen p
  (List.range k).flatMap (outputWord p s) ++
    (List.range (shaved p - k * wordLen p)).map (fun j => (true,false,k*r+j))

def outputInstruction (p : ℕ) (s : RawSlot) : Instruction :=
  let i := ((List.range (blockCount p)).filter fun j => decide (j < s.2.1)).length
  (true,(0,i),outputKeys p s.1,outputSources p s.2.2,outputBits p s.1)

def outputEntry (p : ℕ) (v : RawProduct) (k : ℕ) : Instruction :=
  if k < v.2.length then outputInstruction p (v.2.getD k (0,0,[])) else (false,padRecipe)

def outputTemplate (p : ℕ) (w : RawTable) :=
  w.flatMap (fun v => (List.range (blockCount p)).map (outputEntry p v))

def finishResult (z : (ℕ × List ℕ) × Result) : List Instruction × RowCode :=
  (outputTemplate z.1.1 z.2.2,z.2.1.2)

end Front
