import Jet.VerifierTypes

/-! Room for honest verifier inputs, including the framing of nested evidence. -/

namespace Jet.Chain
open Cslib Turing.MultiTapeTM

theorem room_for_large (W : Tester) (c : ℕ) :
    ∃ N, ∀ h ≥ N, ∀ t ≤ Nat.log 2 (Nat.log 2 h), ∀ p ≥ 2 ^ (h ^ 60), Room W c h t p := by
  obtain ⟨N, bounds⟩ := verification_budget W c
  refine ⟨N, ?_⟩
  intro h hh t ht p hp
  obtain ⟨w, d, s, a, k, seeds, tag, base, sample, tuples⟩ := bounds h hh t ht
  exact ⟨w.trans hp, d.trans hp, s.trans hp, a.trans hp, k.trans hp,
    fun m hm ↦ (seeds m hm).trans hp, tag.trans hp, base.trans hp, sample.trans hp,
    fun m hm u hu ↦ (tuples m hm u hu).trans hp⟩

private theorem evidence_length {p : ℕ} (hp : 1 ≤ p) {A : Evidence} (he : smallEvidence p A) :
    (encEvidence A).length ≤ 8 * p := by
  obtain ⟨y, Z⟩ := A
  obtain ⟨hy, hZ⟩ := he
  change y.length ≤ p at hy
  change (encBundles Z).length ≤ p at hZ
  simp only [encEvidence, length_encProd, encBits_apply]
  omega

private theorem proofData_length {p : ℕ} (hp : 1 ≤ p) {z : List Bool} {m : ℕ}
    {T : List Bool} {As : List Evidence} (hz : z.length ≤ p) (hm : m ≤ p)
    (hT : T.length ≤ p) (ha : As.length ≤ p) (he : ∀ A ∈ As, smallEvidence p A) :
    (encProofData (p, z, m, T, As)).length ≤ 4096 * (p * p) := by
  have items : ∀ A ∈ As, (encEvidence A).length ≤ 8 * p :=
    fun A hA ↦ evidence_length hp (he A hA)
  have listBound : (encList encEvidence As).length ≤ 17 * (p * p) := by
    calc
      (encList encEvidence As).length ≤ As.length * (2 * (8 * p) + 1) :=
        length_encList_le encEvidence As items
      _ ≤ p * (17 * p) := Nat.mul_le_mul ha (by omega)
      _ = _ := by ring
  have pp : p ≤ p * p := Nat.le_mul_of_pos_left _ hp
  simp only [encProofData, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  omega

theorem proofData_small {h : ℕ} (hh : 100 ≤ h) {z : List Bool} {m : ℕ} {T : List Bool}
    {As : List Evidence} (hz : z.length ≤ 2 ^ (h ^ 60)) (hm : m ≤ 2 ^ (h ^ 60))
    (hT : T.length ≤ 2 ^ (h ^ 60)) (ha : As.length ≤ 2 ^ (h ^ 60))
    (he : ∀ A ∈ As, smallEvidence (2 ^ (h ^ 60)) A) :
    (encProofData (2 ^ (h ^ 60), z, m, T, As)).length ≤ 2 ^ (h ^ 61) := by
  refine (proofData_length (Nat.two_pow_pos _) hz hm hT ha he).trans ?_
  rw [show (4096 : ℕ) = 2 ^ 12 by decide, ← pow_add (2 : ℕ) (h ^ 60) (h ^ 60), ← pow_add]
  apply Nat.pow_le_pow_right Nat.two_pos
  have pos : 1 ≤ h ^ 60 := Nat.one_le_pow _ _ (by omega)
  have room := Nat.mul_le_mul_left (h ^ 60) hh
  rw [show h ^ 61 = h ^ 60 * h from pow_succ h 60]
  omega

theorem fits_odd {h t c n i m : ℕ} (ht : 1 ≤ t)
    (eq : n = oddLength (codeBits c (sampleBits h t)) h i m) : 2 ^ baseBits h t ≤ n := by
  have hb : baseBits h t ≤ sampleBits h t := Nat.le_mul_of_pos_left _ ht
  have hc : sampleBits h t ≤ codeBits c (sampleBits h t) :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < 100 * (c + 1))
  have low := Nat.pow_le_pow_right Nat.two_pos (hb.trans hc)
  rw [eq, oddLength, encodeLength]
  omega

end Jet.Chain
