import Jet.Formula
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan

/-! An explicit worst-case hard table on 3(b+1) bits. Use Kannan's
language at the padded length 2^b - 1 so its arity is exact. -/
namespace Jet.Chain
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Filter

def paddedAddress (b : ℕ) (z : List Bool) : List Bool :=
  z ++ List.replicate (2 ^ b - 1 - z.length) false

theorem address_fits (b : ℕ) (hb : 5 ≤ b) : 3 * (b + 1) + 1 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b _ ih => rw [pow_succ]; omega

private theorem small_of_easy {n b : ℕ} {f : (Fin n → Bool) → Bool} (h : Easy f b) :
    complexity interpretation (single f) ≤ 2 ^ b := by
  obtain ⟨W,size,_,ev⟩ := trace_witness h
  have comp : W.Computes interpretation (single f) := by
    intro x
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ev x
  exact (complexity_le_of_computes W comp).trans size

/-- All entries use one fixed PSPACE language. No advice identifies a table. -/
theorem hard_addresses : ∀ᶠ b : ℕ in atTop, ∃ T : List Bool,
    T.length = 2 ^ (3 * (b + 1)) ∧ ¬Easy (MCSP.tableFunction (3 * (b + 1)) T) b ∧
    ∀ z : List Bool, z.length = 3 * (b + 1) →
      (MCSP.tableValue T z = true ↔ paddedAddress b z ∈ Kannan.language 0) := by
  obtain ⟨N,large⟩ := eventually_atTop.mp (Kannan.eventually_exists_isHard 0)
  filter_upwards [eventually_ge_atTop (max N 5)] with b hb
  let n := 2 ^ b - 1
  have fit := address_fits b (le_trans (le_max_right _ _) hb)
  have hn : N ≤ n := by unfold n; omega
  have n1 : n + 1 = 2 ^ b := by unfold n; omega
  have arity : Kannan.arity 0 n = 3 * (b + 1) := by
    rw [Kannan.arity,n1,Nat.log_pow one_lt_two]
  obtain ⟨T,first⟩ := exists_isFirstHardTable (large n hn)
  have hard := first.1
  unfold Kannan.IsHard at hard
  rw [arity,Kannan.threshold,n1,Nat.zero_add,pow_one] at hard
  refine ⟨T,hard.1,fun h => hard.2.not_ge (small_of_easy h),?_⟩
  intro z hz
  have len : (paddedAddress b z).length = n := by
    unfold n paddedAddress
    rw [List.length_append,List.length_replicate]
    omega
  have take : (paddedAddress b z).take (Kannan.arity 0 n) = z := by
    rw [arity,← hz,paddedAddress,List.take_left]
  change _ ↔ ∃ S, IsFirstHardTable (Kannan.IsHard 0 (paddedAddress b z).length) S ∧
    MCSP.tableValue S ((paddedAddress b z).take (Kannan.arity 0 (paddedAddress b z).length)) = true
  rw [len,take]
  constructor
  · exact fun h => ⟨T,first,h⟩
  · rintro ⟨S,hS,h⟩
    have eq : S = T := hS.unique (fun _ hh => hh.1) first
    exact eq ▸ h

end Jet.Chain
