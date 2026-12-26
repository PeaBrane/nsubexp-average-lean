import Front.Atoms
import Front.TestData
import Front.Layout

/-! The summand of a wire atom is one stored bit per block. Other atoms
appear only at index zero and use a single factor that can see the bit. -/
namespace Front
open Cslib.Circuits SumsOfProducts

variable {p K g N : ℕ}

def outside (h : 2 ≤ K) (L : ℕ) (x : Fin p) : Fin K :=
  if x.val < L then ⟨1, h⟩ else ⟨0, by omega⟩

theorem outside_misses (h : 2 ≤ K) (L : ℕ) (x : Fin p) :
    x ∉ blocks p K L (outside h L x) := by
  unfold outside
  split <;> simp [blocks] <;> omega

def pointWeight (k i : Fin K) (a : ℤ) := if i = k then a else 1

theorem prod_pointWeight (k : Fin K) (a : ℤ) : ∏ i, pointWeight k i a = a := by
  rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _)]
  · simp [pointWeight]
  · intro i _ ne
    simp [pointWeight, ne]

def single (k : Fin K) (j : Fin N) (i : Fin K) (a : ℤ) :=
  pointWeight k i (if j.val = 0 then a else 0)

theorem sum_single (pos : 0 < N) (k : Fin K) (a : ℤ) :
    ∑ j : Fin N, ∏ i, single k j i a = a := by
  simp only [single, prod_pointWeight]
  rw [Finset.sum_eq_single_of_mem (⟨0, pos⟩ : Fin N) (Finset.mem_univ _)]
  · simp
  · intro j _ ne
    simp [show j.val ≠ 0 from fun e => ne (Fin.ext e)]

variable {L : ℕ} (h : 2 ≤ K)
  (T : Wire p g → Table (blocks p K L) N)

def atomFactor (a : Atom p g) (j : Fin N) (i : Fin K) (z : Fin p → 𝔽₂) : ℤ :=
  match a with
  | .wire w => bitInt (T w j i (restrictTo (blocks p K L i) z))
  | .coord x => single (outside h L x) j i (bitInt (decide (z x = 1)))
  | .fixed b => single ⟨0, by omega⟩ j i (bitInt b)

theorem atomFactor_eq (pos : 0 < N) (a : Atom p g) (z : Fin p → 𝔽₂) :
    ∑ j, ∏ i, atomFactor h T a j i z =
      a.value (toBool z) (fun w => readTable (T w) z) := by
  cases a with
  | wire w => rfl
  | coord x => exact sum_single pos (outside h L x) _
  | fixed b => exact sum_single pos (⟨0, by omega⟩ : Fin K) _

theorem atomFactor_ignores (a : Atom p g) (j : Fin N) (i : Fin K) :
    DependsOn (atomFactor h T a j i) (blocks p K L i)ᶜ := by
  intro z y agree
  cases a with
  | wire w =>
    have eq : restrictTo (blocks p K L i) z = restrictTo (blocks p K L i) y :=
      funext fun t => agree _ t.property
    simp [atomFactor, eq]
  | fixed => rfl
  | coord x =>
    by_cases same : i = outside h L x
    · subst i
      simp only [atomFactor, agree x (outside_misses h L x)]
    · simp [atomFactor, single, pointWeight, same]

end Front
