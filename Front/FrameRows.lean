import Front.RepeatRowsEval
import Front.RepeatRowsTime

namespace Front

def copyAt (i : ℕ) : LaneGate := ((false,false),i,i)

/-- A block of gates acting between the two idle neighboring blocks.
The right block moves if the middle block changes length. -/
def frameLayer (left right : ℕ) (l : RowLayer) : RowLayer :=
  (left + l.1 + right, (List.range left).map copyAt ++ l.2.map (moveGate left) ++
    (List.range right).map (fun j => copyAt (left + l.1 + j)))

def frameRows (left right : ℕ) (cs : RowCode) : RowCode := cs.map (frameLayer left right)

theorem frameLayer_length (left right : ℕ) (l : RowLayer) :
    (frameLayer left right l).2.length = left + l.2.length + right := by
  simp only [frameLayer, List.length_append, List.length_map, List.length_range]

theorem frameRows_length (left right : ℕ) (cs : RowCode) :
    (frameRows left right cs).length = cs.length := List.length_map _

end Front
