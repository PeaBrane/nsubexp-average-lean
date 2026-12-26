import Jet.Dichotomy
import Jet.GoodScale
import Jet.SliceCode
import Jet.LeafBound

/-! Hardness of one explicitly specified certificate language.
Resource-bounded membership is a separate assertion. -/
namespace Jet.Chain
open Filter
open _root_.Complexity

theorem selection {W : Tester} {t : ℕ → ℕ} {r : List Bool → Cslib.Complexity.PrenexCNF}
    {c N K : ℕ} (red : Reduces r c N) (cap : ∀ h, t h ≤ Nat.log 2 (Nat.log 2 h))
    (start : N ≤ K) (big : spread W c ≤ K) :
    FiniteSelection W t (tagged W r c K t) K := by
  intro h hh ht hard
  let b := sampleBits h (t h)
  have hk : 1000000 ≤ K := by unfold spread at big; omega
  have hk' : 100*(c+1)+2 ≤ K := by unfold spread at big; omega
  have a : 1 ≤ baseBits h (t h) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (show 0 < t h by omega)) (Nat.succ_pos _)
  have hb : N ≤ b := (start.trans ht).trans (Nat.le_mul_of_pos_right _ a)
  obtain ⟨T,good⟩ := red.2.2.2 _ hb
  have spec := good (fieldWidth c b)
  have len := fun z hz => (spec.2.2 z hz).1
  exact dichotomy spec hk (good_scale W red.1 big hh ht) hard
    (tagged_slices (cap h) red.1 hk' hh ht len)

theorem tagged_hard :
    ∃ W r c N K t, Reduces r c N ∧ N ≤ K ∧ spread W c ≤ K ∧
      PTime enc t ∧ Tendsto t atTop atTop ∧ (∀ h, t h ≤ Nat.log 2 (Nat.log 2 h)) ∧
      ∃ I : Set ℕ, AverageCaseHardOn (tagged W r c K t) I ∧
        FormulaHardOn (tagged W r c K t) I := by
  obtain ⟨W,rich⟩ := frequent_records
  obtain ⟨t,poly,grow,cap,past⟩ := slow_clock (R := W.record) (decide_records W) rich
  obtain ⟨r,c,N,red⟩ := reduces
  let K := N + spread W c + 1
  have hN : N ≤ K := by unfold K; omega
  have hk : spread W c ≤ K := by unfold K; omega
  have sel := selection red cap hN hk
  obtain ⟨I,hard⟩ := common_lengths rich past grow (Nat.succ_pos _) sel
  exact ⟨W,r,c,N,K,t,red,hN,hk,poly,grow,cap,I,hard,hard.formulas⟩

end Jet.Chain
