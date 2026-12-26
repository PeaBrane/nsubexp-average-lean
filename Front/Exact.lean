import Front.Certificate
import Front.Budget
import Front.Decoder
import Front.Layout
import Front.TestData

namespace Front
open Cslib Cslib.Circuits SumsOfProducts Filter
noncomputable section

def layoutAt (p : ℕ) := blocks p (blockCount p) (p / (2 * blockCount p))

theorem layoutAt_spec (p : ℕ) :
    DisjointBlocks (layoutAt p) ∧ ∀ i, (layoutAt p i).ncard = p / (2 * blockCount p) := by
  apply layout_spec
  exact (Nat.mul_le_mul_right _ (show blockCount p ≤ 2 * blockCount p by omega)).trans
    (Nat.mul_div_le p _)

namespace Source
variable (S : Source)

/-- A bounded witness circuit accompanied by one bit table for each wire of
its checker. The predicate uses only a single explicit modular equality. -/
def hasData (s : Polynomial ℕ) (x : List Bool) : Prop :=
  ∃ W : Circuit Boolean.signature (S.r x) 1, W.size ≤ s.eval x.length ∧
    ∃ T : WireTables (S.checker x W) (layoutAt (S.width x)),
      valid (S.checker x W) (layoutAt (S.width x)) T

theorem data_sound (s : Polynomial ℕ) (x : List Bool) : S.hasData s x → x ∈ S.H := by
  rintro ⟨W, _, T, validT⟩
  have output := ((valid_iff _ _ T).mp validT).2
  exact (S.correct x).mpr ⟨_, (S.checker_correct x W).mp output⟩

theorem data_complete (h : Collapse) :
    ∃ (s : Polynomial ℕ) (N : ℕ), ∀ x : List Bool, N ≤ x.length →
      (x ∈ S.H ↔ S.hasData s x) := by
  obtain ⟨_, s, easyW⟩ := S.easy h
  obtain ⟨t, polyT, ht⟩ := S.combined_budget s
  obtain ⟨N, hn⟩ := eventually_atTop.mp (data_equivalence h t polyT)
  refine ⟨s, N, fun x large => ⟨fun yes => ?_, S.data_sound s x⟩⟩
  obtain ⟨W, hw, small, _⟩ := easyW x yes
  have size : (S.checker x W).size ≤ t (S.width x) := by
    rw [S.checker_size]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3 small) _) 17).trans (ht x)
  exact ⟨W, small, (hn _ (large.trans (S.length_le x)) (S.checker x W) size _
    (layoutAt_spec _).1).mpr ((S.checker_correct x W).mpr hw)⟩

def readsData (s : Polynomial ℕ) (V : ShortVerifier) : Prop :=
  ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length → (x ∈ V.language ↔ S.hasData s x)

/-- The outstanding premise concerns a fixed representation of finite data.
It includes uniform multitape implementation and the verifier's cost. -/
theorem transfer_of_readers (readers : ∀ s : Polynomial ℕ, ∃ V, S.readsData s V) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply separation_of_frontier
  intro h
  obtain ⟨s, m, complete⟩ := S.data_complete h
  obtain ⟨V, n, read⟩ := readers s
  obtain ⟨x, large, diff⟩ := S.disagree V.language (V.small S.e) (max m n)
  obtain ⟨hm, hn⟩ := max_le_iff.mp large
  exact diff ((complete x hm).trans (read x hn).symm)

end Source
end
end Front
