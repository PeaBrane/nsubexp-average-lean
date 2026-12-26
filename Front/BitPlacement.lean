import Front.FreeBits
import Front.Recipe

namespace Front
open SumsOfProducts

variable {p : ℕ} (h : Fits p) (x : CoreWords p)

/-- The tag and offset depend only on the position. The constant bits
depend on one short assignment and are reused for all outer fixings. -/
def sourceAt (h : Fits p) (x : CoreWords p) (i : Fin (shaved p)) : BitSource :=
  match (wordIndex h.words).symm i with
  | .inl (k,t) =>
    match (coreIndex h).symm t with
    | .inl j => (false,decide (x k j = 1),0)
    | .inr j => (true,false,(freeSerial p (.inl (k,j))).val)
  | .inr j => (true,false,(freeSerial p (.inr j)).val)

theorem sourceAt_bound (i : Fin (shaved p)) : (sourceAt h x i).2.2 ≤ p := by
  unfold sourceAt
  split
  · split
    · exact Nat.zero_le _
    · exact (Fin.isLt _).le.trans (freeBits_le h)
  · exact (Fin.isLt _).le.trans (freeBits_le h)

theorem sourceAt_eq (u : Fixing p) (i : Fin (shaved p)) :
    takeSource (freeNumber p u).val (sourceAt h x i) =
      toBool ((wordEquiv h.words).symm ((coreSplit h).symm (x,u.2),u.1)) i := by
  obtain ⟨z, rfl⟩ := (wordIndex h.words).surjective i
  rcases z with ⟨k,t⟩ | j
  · obtain ⟨z,rfl⟩ := (coreIndex h).surjective t
    cases z <;> simp [sourceAt, toBool, wordEquiv, coreSplit, takeSource,
      freeNumber_testBit, freePoint]
    rfl
  · simp [sourceAt, toBool, wordEquiv, takeSource, freeNumber_testBit, freePoint]
    rfl

def sources (h : Fits p) (x : CoreWords p) := List.ofFn (sourceAt h x)

theorem sources_eq (u : Fixing p) :
    (sources h x).map (takeSource (freeNumber p u).val) =
      boolsOf ((wordEquiv h.words).symm ((coreSplit h).symm (x,u.2),u.1)) := by
  rw [sources, List.map_ofFn, boolsOf]
  exact congrArg List.ofFn (funext (sourceAt_eq h x u))

end Front
