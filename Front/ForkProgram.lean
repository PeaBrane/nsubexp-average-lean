import Front.HiddenProgram

namespace Front

/-- A, coordinate count, then the omitted coordinates of each of the 2^A terms. -/
abbrev NodeInput := (ℕ × ℕ) × LabelList
abbrev ForkOutput := RouteTables × NodeInput × NodeInput × NodeInput

def splitNode (z : NodeInput × List ℕ) : ForkOutput :=
  let a := z.1.1.1
  let q := prefixWidth a
  let l := z.1.1.2 - q
  let oms := suffixTable q l z.1.2
  let data := buildRoute (((a,z.2),l),oms)
  let side := fun b => ((a + q, l*2), sideTable l b oms data.2.2)
  let joint := ((a + 2*q, l*2), jointTable l oms data.2.2)
  (data, side false, side true, joint)

end Front
