import Front.RepeatEval
import Front.LeafWidth

namespace Front

/-- Independent copies with both input and output strides recorded for composition. -/
def repeatRows (rows : ℕ) (cs : RowCode) : RowCode :=
  cs.map fun l => (rows * l.1, repeatLayer rows l)

theorem repeatRows_length (rows : ℕ) (cs : RowCode) :
    (repeatRows rows cs).length = cs.length := List.length_map _

end Front
