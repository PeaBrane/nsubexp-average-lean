import Front.WordUpdate

/-! One layer of binary gates. Each instruction is shared by a power of two
copies of a computation. The copy number occupies the low address bits. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev LaneGate := SignedBit × ℕ × ℕ
def encLaneGate := encProd encPairBit (encProd encNat encNat)

-- Residue bits, number of low address bits and total output length.
abbrev LaneHeader := ℕ × ℕ × ℕ
def encLaneHeader := encProd encUnary (encProd encUnary encNat)
abbrev LaneLayer := LaneHeader × List LaneGate
def encLaneLayer := encProd encLaneHeader (encList encLaneGate)
abbrev LaneInput := List ℕ × LaneLayer
def encLaneInput := encProd (encList encNat) encLaneLayer

def emptyGate : LaneGate := ((false,false),0,0)
def gateAt (l : LaneLayer) (i : ℕ) := l.2.getD (i >>> l.1.2.1) emptyGate
def laneRead (q a i : ℕ) := a * 2 ^ q + i % 2 ^ q

def evalLane (xs : List ℕ) (l : LaneLayer) (i : ℕ) : ℕ :=
  let g := gateAt l i
  let q := l.1.2.1
  residueWord l.1.1 (residueOp l.1.1 g.1
    (xs.getD (laneRead q g.2.1 i) 0) (xs.getD (laneRead q g.2.2 i) 0))

def laneStep (xs : List ℕ) (l : LaneLayer) :=
  (List.range l.1.2.2).map (evalLane xs l)

def laneWidth (v : LaneInput) :=
  (encLaneHeader v.2.1).length +
    listMax (fun x => (encNat x).length) v.1 +
    listMax (fun g => (encLaneGate g).length) v.2.2 +
    Nat.size (v.1.length + v.2.2.length + v.2.1.2.2 + v.2.1.2.2)

def laneVolume (v : LaneInput) := (encLaneInput v).length + v.2.1.2.2

abbrev FromLane {A : Type} (a : A ↪ List Bool) (g : LaneInput → A) :=
  Fast laneWidth laneVolume encLaneInput a g

def LaneBatch {A : Type} (a : A ↪ List Bool) (f : LaneInput → List A) :=
  FromLane (encList a) f ∧ Narrow laneWidth (fun v => listMax (fun x => (a x).length) (f v))

def laneIds (v : LaneInput) := List.range v.2.1.2.2

theorem laneStep_length (xs : List ℕ) (l : LaneLayer) :
    (laneStep xs l).length = l.1.2.2 := by simp [laneStep]

theorem laneStep_width (xs : List ℕ) (l : LaneLayer) :
    listMax (fun x => (encNat x).length) (laneStep xs l) ≤ l.1.1 + 1 := by
  apply listMax_le
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact (residueWord_size _ _).le

end Front
