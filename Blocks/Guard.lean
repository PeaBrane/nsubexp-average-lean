import Blocks.Degree
import Blocks.TimeScale

/-! Delayed padding. Only positive reports of hardness at *shorter* lengths
can constrain the padding. A search may take arbitrarily long. -/

namespace Delay

open Filter Complexity

def hard (H : Lang) (i m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ InSizeDepth .binary (atLength H m) (m ^ (i*i)) (i*i * Nat.log2 m ^ 1)

/-- The finite search for a positive report may use its entire clock. -/
def seen (M : TuringMachine) (n i j : ℕ) : Prop :=
  M.Outputs (encode (i, j)) [true] n

def reports (H : Lang) (M : TuringMachine) : Prop :=
  ∀ i j : ℕ, hard H i j ↔ ∃ t, seen M t i j

def guard (M : TuringMachine) (n m : ℕ) : Prop :=
  ∀ i ≤ n, ∀ j < m, seen M n i j → m ^ i ≤ n

theorem outputs_mono {M : TuringMachine} {x y : List Bool} {t t' : ℕ}
    (h : M.Outputs x y t) (le : t ≤ t') : M.Outputs x y t' := by
  induction le with
  | refl => exact h
  | @step u _ ih =>
    have same : M.run x (u + 1) = M.run x u := by
      rw [TuringMachine.run, TuringMachine.step, ih.1]
    unfold TuringMachine.Outputs
    rw [same]
    exact ih

theorem arbitrarily_hard {H : Lang} (h : H ∉ NC 1) (i : ℕ) :
    ∃ᶠ m in atTop, hard H i m := by
  intro easy
  apply h
  refine ⟨i*i, ?_⟩
  filter_upwards [easy, eventually_ge_atTop 2] with m e hm
  exact of_not_not fun fail ↦ e ⟨hm, fail⟩

theorem guard_slow {H : Lang} (h : H ∉ NC 1) {M : TuringMachine}
    (correct : reports H M) : slow (guard M) := by
  intro i
  obtain ⟨j, hj⟩ := (arbitrarily_hard h i).exists
  obtain ⟨t, ht⟩ := (correct i j).mp hj
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop t,
    eventually_ge_atTop (j ^ i)] with n hi st limit
  intro m g
  by_cases lt : j < m
  · exact g i hi j lt (outputs_mono ht st)
  · exact (Nat.pow_le_pow_left (by omega : m ≤ j) i).trans limit

/-- At the first length hard for k, the guard accepts the entire slice.
The reporter need not have *found* this length yet. -/
theorem first_slice {H : Lang} (h : H ∉ NC 1) {M : TuringMachine}
    (correct : reports H M) (k : ℕ) :
    ∃ m, hard H k m ∧ guard M (m ^ k) m := by
  classical
  have ex := (arbitrarily_hard h k).exists
  let m := Nat.find ex
  have hm : hard H k m := Nat.find_spec ex
  refine ⟨m, hm, ?_⟩
  intro i _ j hj found
  by_cases le : i ≤ k
  · exact Nat.pow_le_pow_right (by have := hm.1; omega) le
  obtain ⟨hj2, hi⟩ := (correct i j).mpr ⟨_, found⟩
  have ksq : k*k ≤ i*i := Nat.mul_self_le_mul_self (by omega)
  exfalso
  apply Nat.find_min ex hj
  refine ⟨hj2, fun small ↦ hi (in_size_mono small ?_ ?_)⟩
  · exact Nat.pow_le_pow_right (by omega) ksq
  · exact Nat.mul_le_mul_right _ ksq

end Delay
