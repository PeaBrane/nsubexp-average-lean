import Front.LeafGates

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {A B C : Type}

def mapGate (f : A → B) (g : IndexedGate A) : IndexedGate B :=
  (g.1, f g.2.1, f g.2.2)

def numbered [DecidableEq A] (keys : List A) (outputs : List B) (g : B → IndexedGate A) : RowLayer :=
  (keys.length, outputs.map fun b => mapGate (fun a => keys.idxOf a) (g b))

def serial {n : ℕ} (e : A ≃ Fin n) (v : A → B) :=
  List.ofFn fun i => v (e.symm i)

def listed [DecidableEq A] (keys : List A) (g : C → A → IndexedGate A)
    (ts : List C) : RowCode :=
  ts.map fun t => numbered keys keys (g t)

def groupByKey [DecidableEq A] [DecidableEq B] (f : A → B) (keys : List A) : GroupOrder A B :=
  let members (s : B) := keys.filter fun a => decide (f a = s)
  ⟨f, members, fun a => (members (f a)).idxOf a⟩

def listTotals [DecidableEq A] [DecidableEq B] (key : A → B) (xs : List A)
    (ys : List B) (d : A) (t : ℕ) : RowCode :=
  let q := groupByKey key xs
  listed xs q.addAt (List.range t) ++ [numbered xs ys (q.first d)]

def encIndexGate (a : A ↪ List Bool) := encProd encPairBit (encProd a a)

end Front
