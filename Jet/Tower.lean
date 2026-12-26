import Jet.ShortProofs

/-! Selection at the last hard level of a finite tower.
Level 0 denotes the even branch. Level i+1 uses the amplified output of
the next polynomial. The finite inputs below remain obligations. -/

namespace Jet
open Complexity SumsOfProducts Filter

/-- Costs at and after i fit the description budget. -/
def suffixFits (cost : ℕ → ℕ) (s d i : ℕ) : Prop :=
  ∀ j, i ≤ j → j ≤ s → cost j ≤ d

theorem suffix_cut {cost : ℕ → ℕ} {s d : ℕ} (last : cost s ≤ d) :
    suffixFits cost s d 0 ∨
    ∃ i, i < s ∧ d < cost i ∧ suffixFits cost s d (i+1) := by
  classical
  let H := (Finset.range s).filter fun i => d < cost i
  by_cases ne : H.Nonempty
  · let i := H.max' ne
    have mem : i ∈ H := Finset.max'_mem H ne
    obtain ⟨lt,gt⟩ := Finset.mem_filter.mp mem
    refine Or.inr ⟨i,Finset.mem_range.mp lt,gt,?_⟩
    intro j hij hjs
    rcases hjs.eq_or_lt with rfl | hjs
    · exact last
    by_contra! bad
    exact (Nat.not_le_of_lt hij) (Finset.le_max' H j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hjs,bad⟩))
  left
  intro j _ hjs
  rcases hjs.eq_or_lt with rfl | hjs
  · exact last
  by_contra! bad
  exact ne ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjs,bad⟩⟩

/-- Finite data demanded from the tower, the sample check and amplification.
The functions F include the unused input coordinates. The correctness
condition only asks for agreement when the whole relevant suffix fits. -/
structure Tower (L : Lang) (h t K : ℕ) where
  s : ℕ
  n : ℕ → ℕ
  F : ∀ i, BoolFun (Fin (n i))
  cost : ℕ → ℕ
  loss : ℕ
  terminal : cost s ≤ depthCap h t
  drop : ∀ i < s, cost i ≤ cost (i+1) + loss
  long : ∀ i ≤ s, h ≤ n i
  even : logSize (n 0) ≤ K * baseBits h t
  odd : ∀ i < s, logSize (n (i+1)) ≤ K * sampleBits h t
  correct : ∀ i ≤ s, suffixFits cost s (depthCap h t) i → slice L (n i) = F i
  diagonal : ∀ f, Easy f (sampleBits h t / K) →
    correlation (F 0) (binaryPredictor f) ≤ 1 / (2:ℝ) ^ (sampleBits h t / K)
  reconstruct : ∀ i < s, ∀ f, Easy f (depthCap h t / K) →
    1 / (2:ℝ) ^ (depthCap h t / K) < correlation (F (i+1)) (binaryPredictor f) →
    cost (i+1) + loss ≤ depthCap h t

theorem Tower.select {L : Lang} {h t K : ℕ} (A : Tower L h t K) :
    ∃ n, h ≤ n ∧ (AtBudget L n (baseBits h t) (sampleBits h t) K ∨
      AtBudget L n (sampleBits h t) (depthCap h t) K) := by
  rcases suffix_cut A.terminal with all | ⟨i,lt,hard,fit⟩
  · refine ⟨_,A.long 0 (Nat.zero_le _), Or.inl ⟨A.even,?_⟩⟩
    intro f small
    rw [A.correct 0 (Nat.zero_le _) all]
    exact A.diagonal f small
  · refine ⟨_,A.long (i+1) lt, Or.inr ⟨A.odd i lt,?_⟩⟩
    intro f small
    rw [A.correct (i+1) lt fit]
    exact le_of_not_gt fun high => hard.not_ge
      ((A.drop i lt).trans (A.reconstruct i lt f small high))

/-- Conditional reduction with all remaining assertions at finite lengths.
P must be a single polynomial-time predicate, with no extra advice string. -/
def TowerConstruction : Prop :=
    ∀ (W : Tester) (t : ℕ → ℕ), PTime enc t → Tendsto t atTop atTop →
      (∀ h, t h ≤ Nat.log 2 (Nat.log 2 h)) →
      ∃ (P : List Bool × List Bool → Prop) (K : ℕ), 0 < K ∧ PDec enc P ∧
        ShortProofs P t ∧ ∀ h, K ≤ h → K ≤ t h →
          W.hard h (depthCap h (t h) + K * (sampleBits h (t h) + logSize h)) →
          Nonempty (Tower (recognized P) h (t h) K)

theorem qualitative_of_towers (build : TowerConstruction) :
    ∃ L ∈ Delay.NSUBEXP, AverageCaseHard L := by
  apply qualitative_of_selector
  intro W t poly grow cap
  obtain ⟨P,K,pos,dec,short,tower⟩ := build W t poly grow cap
  refine ⟨recognized P,K,pos,verifier_of_certificates dec short,?_⟩
  intro h hk ht hard
  obtain ⟨A⟩ := tower h hk ht hard
  exact A.select

end Jet
