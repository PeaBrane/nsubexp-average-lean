import Front.ForkSpec
import Front.ForkTime
import Front.CoreReads

namespace Front
open SumsOfProducts

def rootNode (z : ℕ × List ℕ) : NodeInput :=
  let a := termWidth (blockCount z.1)
  let n := coreLen z.1
  ((a,n), (z.2.filter fun i => decide (i < 2 ^ a)).map fun _ => List.range n)

def nodeLeaf (z : NodeInput × List ℕ) : LeafData :=
  (List.range z.1.1.2, taggedViews z.1.2, z.2)

end Front
