import Front.Lane
import Front.ProductBatch

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev LaneCode := List LaneLayer
def encLaneCode := encList encLaneLayer
def instWidth (l : LaneLayer) :=
  (encLaneHeader l.1).length + listMax (fun g => (encLaneGate g).length) l.2
def wordMax := listMax (fun x => (encNat x).length)
def widthMax := listMax instWidth
def targetMax := listMax (fun l : LaneLayer => l.1.2.2)

def LaneBudget (code : ProductInput → LaneCode) :=
  Narrow prodWidth (fun v => (code v).length) ∧
  Narrow prodWidth (fun v => widthMax (code v)) ∧
  Bounded prodWidth prodVolume (fun v => targetMax (code v))

def stateCount (ls : LaneCode) (xs : List ℕ) := xs.length + targetMax ls
def stateWidth (ls : LaneCode) (xs : List ℕ) := wordMax xs + widthMax ls + 1
def stateSize (ls : LaneCode) (xs : List ℕ) := stateCount ls xs * (2 * stateWidth ls xs + 1)
def lanePassWidth (ls : LaneCode) (xs : List ℕ) :=
  widthMax ls + stateWidth ls xs +
    Nat.size (stateCount ls xs + (encLaneCode ls).length + targetMax ls + targetMax ls)
def lanePassVolume (ls : LaneCode) (xs : List ℕ) :=
  2 * stateSize ls xs + 1 + (encLaneCode ls).length + targetMax ls

end Front
