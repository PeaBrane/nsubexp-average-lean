import Front.LocalActs
import Front.GroupWidth
import Front.GroupBudget

namespace Front

variable {P X A B C : Type} [DecidableEq X] {k t len n b d h : ℕ}
    (x y z : P ≃ Fin k) (v : P → SubsetLabel)
    (S : Finset (Finset X)) (p : ↥S ≃ Fin t)
    (coord : X ≃ Fin len) (xs : List X) (N : ℕ)

/-- One group shares the three child programs across masks. A single
permutation brings together values of the same point in all three tables. -/
theorem groupRows_spec (hv : Function.Injective v)
    (size : xs.length = len) (nd : xs.Nodup) (cover : ∀ i, i ∈ xs)
    (big : 2 ^ len ≤ N) (ratio : 2 ^ len = 2*t)
    {cs ds zs : RowCode} {i : A ≃ Fin n} {j : B ≃ Fin b} {a : C ≃ Fin d}
    {l : Operation A P} {r : Operation B P} {q : Operation C P}
    (hl : Acts cs i x l) (hr : Acts ds j y r) (hd : Acts zs a z q)
    (wl : FitsRows n k (h*k) cs) (wr : FitsRows b k (h*k) ds) (wd : FitsRows d k (h*k) zs) :
    let data := rankData coord xs N S p
    let run := groupRows data (siblings x y z v n b d cs ds zs)
    let m := 2 ^ len
    ∃ f : Finset X ≃ Fin m,
      subsetTable data.1.1 data.1.2 = serial f (labelSet (fun i => (coord i).val) xs) ∧
      run.length ≤ cs.length + ds.length + zs.length + (rankDepth len + 3) ∧
      FitsRows (m*n+m*b+t*d) (k*t) (max (5*h) 12 * (k*t)) run ∧
      Acts run (childOrder f p i j a) (blockOrder x p) (groupOp S xs l r q) := by
  let u := labelSet (fun i => (coord i).val) xs
  have hc : Function.Injective (fun i => (coord i).val) := fun _ _ h => coord.injective (Fin.ext h)
  have hu := labelSet_injective _ xs hc cover
  obtain ⟨f,tab,depth,width,wired,eval⟩ :=
    packRanks_spec coord xs N S p size nd cover big (by omega)
  have acts : Acts (packRanks (rankData coord xs N S p)) (tripleOrder f p) p (rankOp S xs) :=
    ⟨wired, eval⟩
  have eq := groupRows_eq x y z v S f p u n b d cs ds zs (rankData coord xs N S p) tab rfl
  refine ⟨f,tab,?_⟩
  rw [eq]
  refine ⟨?_, ?_, localRows_acts x y z v S f p u xs hu hv hl hr hd acts⟩
  · rw [localRows_length]
    omega
  · exact (localRows_size x y z v S f p u hu hv wl wr wd width).mono
      (groupWidth_bound ratio le_rfl le_rfl le_rfl)

end Front
