import Front.ReadProduct

namespace Front
namespace ReadProduct

variable {κ ν : Type} (f : κ → ReadProduct ν)

def hasMask : ReadProduct ν → Bool
  | .masked => true
  | .reads _ => false

/-- Substitute each request in order. A single masked factor masks the whole product. -/
def substReads : ReadProduct κ → ReadProduct ν
  | .masked => .masked
  | .reads xs =>
    let ys := xs.map f
    if ys.any hasMask then .masked else .reads (ys.flatMap slots)

theorem substReads_masked : substReads f .masked = .masked := rfl

theorem substReads_reads (xs : List κ) :
    substReads f (.reads xs) =
      if (xs.map f).any hasMask
      then .masked else .reads ((xs.map f).flatMap slots) := rfl

theorem substReads_singleton (x : κ) : substReads f (.reads [x]) = f x := by
  simp only [substReads, List.map_cons, List.map_nil]
  cases f x <;> simp [hasMask, slots]

theorem substReads_mul (x y : ReadProduct κ) :
    substReads f (x * y) = substReads f x * substReads f y := by
  cases x <;> cases y
  · rfl
  · rename_i ys
    change (masked : ReadProduct ν) = masked * substReads f (.reads ys)
    cases substReads f (.reads ys) <;> rfl
  · rename_i xs
    change (masked : ReadProduct ν) = substReads f (.reads xs) * masked
    cases substReads f (.reads xs) <;> rfl
  · rename_i xs ys
    change substReads f (.reads (xs ++ ys)) = _
    simp only [substReads, List.map_append, List.any_append, List.flatMap_append]
    cases (xs.map f).any hasMask <;> cases (ys.map f).any hasMask <;> rfl

end ReadProduct

theorem Schedule.requests_subst {I X J κ ν : Type} {d : ℕ} {U : J → Finset X}
    (tree : Schedule d I X J U) [Fintype X] [DecidableEq X] [Fintype J]
    (request : Factors I X J κ) (f : κ → ReadProduct ν) (k : tree.network.Key) :
    ReadProduct.substReads f (tree.requests request k) =
      tree.network.load (fun j i z ↦ f (request j i z)) k := by
  refine tree.load_rel (fun _ (a : ReadProduct κ) (b : ReadProduct ν) ↦
    ReadProduct.substReads f a = b) (fun _ ↦ rfl) (fun h ↦ h) ?_ 1
    (fun j i z ↦ ReadProduct.reads [request j i z]) (fun j i z ↦ f (request j i z))
    (fun j i z ↦ ReadProduct.substReads_singleton f (request j i z)) k
  intro n a b r s hr hs
  rw [ReadProduct.substReads_mul, hr, hs]

end Front
