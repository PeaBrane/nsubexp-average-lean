import Front.RankPart

namespace Front

/-- Two inputs, the correction, left and right scratch space and one running total. -/
abbrev RankSlot (A : Type) := Fin 6 × A

def carry {A : Type} (a : A) : IndexedGate A := ((false,false),a,a)
def clearGate {A : Type} (a : A) : IndexedGate A := ((true,false),a,a)

variable {A C : Type}

def rankInit (size : A → ℕ) (k i : ℕ) (a : RankSlot A) : IndexedGate (RankSlot A) :=
  if a.1 = 3 then
    if size a.2 = i then carry (0,a.2) else clearGate a
  else if a.1 = 4 then
    if size a.2 = k - i then carry (1,a.2) else clearGate a
  else carry a

def rankButterfly (has : C → A → Bool) (drop : C → A → A)
    (inverse : Bool) (c : C) (a : RankSlot A) : IndexedGate (RankSlot A) :=
  if has c a.2 && (a.1 == 3 || (!inverse && a.1 == 4)) then
    (if inverse then (true,false) else (false,true), a, a.1, drop c a.2)
  else carry a

def rankMultiply (a : RankSlot A) : IndexedGate (RankSlot A) :=
  if a.1 = 3 then ((true,true),a,4,a.2) else carry a

def rankAccumulate (size : A → ℕ) (k : ℕ) (a : RankSlot A) : IndexedGate (RankSlot A) :=
  if a.1 = 5 ∧ size a.2 = k then ((false,true),a,3,a.2) else carry a

variable {X : Type} [DecidableEq X]

def rankSweep (neg : Bool) (i : X) : RankSlot (Finset X) → IndexedGate (RankSlot (Finset X)) :=
  rankButterfly (fun x s => decide (x ∈ s)) (fun x s => s.erase x) neg i

def pairGates (xs : List X) (p : ℕ × ℕ) :
    List (RankSlot (Finset X) → IndexedGate (RankSlot (Finset X))) :=
  [rankInit Finset.card p.1 p.2] ++ xs.map (rankSweep false) ++
    [rankMultiply] ++ xs.map (rankSweep true) ++ [rankAccumulate Finset.card p.1]

theorem pairGates_length (xs : List X) (p : ℕ × ℕ) :
    (pairGates xs p).length = 2 * xs.length + 3 := by
  simp only [pairGates, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

end Front
