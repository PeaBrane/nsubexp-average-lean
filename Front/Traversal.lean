import Front.NodeProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev Visit := (Bool × ℕ) × NodeInput
abbrev Pending (A : Type) := List Visit × List A
abbrev MergeInput (A : Type) := (ℕ × NodeInput) × RouteTables × A × A × A

def encVisit := encProd (encProd encBool encUnary) encNodeInput
def encPending {A : Type} (v : A ↪ List Bool) := encProd (encList encVisit) (encList v)
def encMerge {A : Type} (v : A ↪ List Bool) :=
  encProd (encProd encUnary encNodeInput) (encProd encRouteTables (encProd v (encProd v v)))

structure Traversal (A : Type) where
  leaf : LeafData → A
  merge : MergeInput A → A

variable {A : Type}

def pushIfFits (v : A ↪ List Bool) (limit : ℕ) (x : A) (xs : List A) :=
  if (v x).length ≤ limit then x :: xs else xs

namespace Traversal

def Timed (t : Traversal A) (v : A ↪ List Bool) : Prop :=
  ComputableInPolyTime t.leaf encLeafData v ∧ ComputableInPolyTime t.merge (encMerge v) v

variable (t : Traversal A) (v : A ↪ List Bool) (ids : List ℕ)

/-- At a fork the merge gets the child depth, the original node,
the computed routing tables and the three completed children in order. -/
def eval : ℕ → NodeInput → A
  | 0, z => t.leaf (nodeLeaf (z,ids))
  | d+1, z =>
    let w := splitNode (z,ids)
    t.merge ((d,z),w.1,eval d w.2.1,eval d w.2.2.1,eval d w.2.2.2)

def steps : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + (steps d + (steps d + (steps d + 1)))

def Within (limit : ℕ) : ℕ → NodeInput → Prop
  | 0, z => (encVisit ((false,0),z)).length ≤ limit ∧ (v (t.eval ids 0 z)).length ≤ limit
  | d+1, z =>
    let w := splitNode (z,ids)
    (encVisit ((false,d+1),z)).length ≤ limit ∧ (encVisit ((true,d),z)).length ≤ limit ∧
    (v (t.eval ids (d+1) z)).length ≤ limit ∧
    Within limit d w.2.1 ∧ Within limit d w.2.2.1 ∧ Within limit d w.2.2.2

variable (limit : ℕ)

def enter (d : ℕ) (z : NodeInput) (cs : List Visit) :=
  let w := splitNode (z,ids)
  let push := pushIfFits encVisit limit
  push ((false,d),w.2.1) (push ((false,d),w.2.2.1) (push ((false,d),w.2.2.2)
    (push ((true,d),z) cs)))

variable [Inhabited A]

def finish (d : ℕ) (z : NodeInput) (xs : List A) :=
  t.merge ((d,z),(splitNode (z,ids)).1,
    xs.tail.tail.headD default,xs.tail.headD default,xs.headD default)

def step (st : Pending A) : Pending A :=
  let cmd := st.1.headD default
  let z := cmd.2
  let d := cmd.1.2
  let xs := st.2
  if st.1.isEmpty then st
  else if cmd.1.1 then
    (st.1.tail, pushIfFits v limit (t.finish ids d z xs) xs.tail.tail.tail)
  else if d = 0 then
    (st.1.tail, pushIfFits v limit (t.leaf (nodeLeaf (z,ids))) xs)
  else (enter ids limit (d-1) z st.1.tail, xs)

end Traversal
end Front
