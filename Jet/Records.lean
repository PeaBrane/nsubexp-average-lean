import Jet.Verifier
import Jet.Parameters

/-! Synchronizing the witness and the running-time parameter at first records.
No computability of the set of good indices, or rate of the original lower
bound, is needed for this combinatorial step. -/
namespace Jet

open Filter Cslib MCSP Turing.MultiTapeTM ComputableInPolyTime

structure Tester where
  c : ℕ
  V : ℕ × List Bool → Bool
  poly : ComputableInPolyTime V (encProd encUnary encBits) encBool

def Tester.bits (W : Tester) (h : ℕ) := h + W.c * Nat.log 2 (h + 2)

def Tester.accepts (W : Tester) (h : ℕ) (T : List Bool) :=
  T.length = 2 ^ W.bits h ∧ W.V (h,T) = true

def Tester.hard (W : Tester) (h D : ℕ) : Prop :=
  (∃ T, W.accepts h T) ∧ ∀ T, W.accepts h T → ¬Easy (tableFunction (W.bits h) T) D

def Tester.record (W : Tester) (h k : ℕ) : Prop :=
  W.hard h (k ^ 4 * logSize h)

def Tester.frequentlyHard (W : Tester) := ∀ k, ∃ h, k ≤ h ∧ W.record h k

theorem Tester.lower {W : Tester} {h D d : ℕ} (hard : W.hard h D) (hle : d ≤ D) :
    W.hard h d := by
  refine ⟨hard.1, ?_⟩
  rintro T ok ⟨C, low, eval⟩
  exact hard.2 T ok ⟨C, low.trans hle, eval⟩

theorem frequent_records : ∃ W : Tester, W.frequentlyHard := by
  obtain ⟨c,p,V,I,hp,poly,inf,yes,no⟩ := explicit_minimum
  have peq : p = fun h => h + c * Nat.log 2 (h + 2) := funext hp
  subst p
  refine ⟨⟨c,V,poly⟩, ?_⟩
  intro k
  obtain ⟨N,hn⟩ := eventually_atTop.mp (no (k^4))
  have ex : ∃ h ∈ I, max k N ≤ h := by
    by_contra! h
    exact inf ((Set.finite_Iio (max k N)).subset (fun x hx => h x hx))
  obtain ⟨h,hi,big⟩ := ex
  obtain ⟨hk,hN⟩ := max_le_iff.mp big
  exact ⟨h,hk,yes h hi,fun T ok => hn h hN hi T ok.1 ok.2⟩

/-- A clock is only allowed to use records it has already seen. -/
def Tester.past (W : Tester) (t : ℕ → ℕ) : Prop :=
  ∀ h, 0 < t h → ∃ i, t h ≤ i ∧ i < h ∧ W.record i (t h)

theorem first_record {W : Tester} (rich : W.frequentlyHard) {t : ℕ → ℕ}
    (seen : W.past t) (k : ℕ) : ∃ h, k ≤ h ∧ W.record h (t h) := by
  classical
  let h := Nat.find (rich k)
  have recAt : k ≤ h ∧ W.record h k := Nat.find_spec (rich k)
  have le : t h ≤ k := by
    by_contra! gt
    obtain ⟨i,hi,lt,ok⟩ := seen h (Nat.zero_le k |>.trans_lt gt)
    exact Nat.find_min (rich k) lt
      ⟨gt.le.trans hi, Tester.lower ok (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left gt.le 4))⟩
  exact ⟨h,recAt.1, Tester.lower recAt.2
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 4))⟩

/-- The depth reserve can absorb a fixed multiple of the log-size overhead. -/
theorem at_records {W : Tester} (rich : W.frequentlyHard) {t : ℕ → ℕ}
    (seen : W.past t) (grow : Tendsto t atTop atTop) (K : ℕ) :
    ∀ k, ∃ h, k ≤ h ∧ k ≤ t h ∧
      W.hard h (depthCap h (t h) + K * (sampleBits h (t h) + logSize h)) := by
  intro k
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((grow.eventually (eventually_ge_atTop k)).and (grow.eventually (scale_room K)))
  obtain ⟨h,hh,hard⟩ := first_record rich seen (max k N)
  obtain ⟨hk,hn⟩ := max_le_iff.mp hh
  obtain ⟨ge,room⟩ := hN h hn
  exact ⟨h,hk,ge,Tester.lower hard (room h)⟩

end Jet
