import Jet.WordTypes
import Jet.Tagged
import Jet.SizeCap

/-! One padding budget for table verification and all encoded circuit bundles. -/

namespace Jet.Chain
open Filter Cslib.Complexity.DepthPreservingBFNW.Internal

private theorem linear_cap {h n : ℕ} (hh : 32 ≤ h) (bound : n ≤ 32 * h) : n ≤ h ^ 60 := by
  calc
    n ≤ 32 * h := bound
    _ ≤ h * h := Nat.mul_le_mul_right h hh
    _ = h ^ 2 := (pow_two h).symm
    _ ≤ h ^ 60 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem prod_cap {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem sum_cap {x y a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) :
    x + y ≤ 2 ^ (a + 1) := by
  rw [pow_succ]
  omega

private theorem succ_cap {x a : ℕ} (hx : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  sum_cap hx (Nat.two_pow_pos _)

private theorem pair_cap {x a : ℕ} (hx : x ≤ 2 ^ a) : 2 * x + 1 ≤ 2 ^ (a + 1 + 1) := by
  rw [two_mul]
  exact succ_cap (sum_cap hx hx)

private theorem cube_cap {x a : ℕ} (hx : x ≤ 2 ^ a) : x ^ 3 ≤ 2 ^ (a * 3) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx 3

/-- The two list encodings each double their payload and add one delimiter. -/
theorem bundle_length_le {h m u w d : ℕ} (hh : 32 ≤ h)
    (hm : m ≤ 2 ^ h) (hu : u ≤ 2 ^ h) (hw : w ≤ h) (hd : d ≤ h) :
    (m + 1) * (2 * (w * (2 * (u * w + 2 ^ d + 2) ^ 3 + 1)) + 1) ≤ 2 ^ (h ^ 60) := by
  have width : w ≤ 2 ^ h := hw.trans Nat.lt_two_pow_self.le
  have gates : 2 ^ d ≤ 2 ^ (h + h) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have inner := succ_cap (succ_cap (sum_cap (prod_cap hu width) gates))
  have words := prod_cap width (pair_cap (cube_cap inner))
  have total := prod_cap (succ_cap hm) (pair_cap words)
  exact total.trans (Nat.pow_le_pow_right Nat.two_pos (linear_cap hh (by omega)))

private theorem base_le_sample (h t : ℕ) : baseBits h t ≤ sampleBits h t := by
  by_cases ht : t = 0
  · simp [ht, baseBits, sampleBits]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht)

private theorem code_components {c b h : ℕ} (hh : 32 ≤ h) (hc : codeBits c b ≤ h) :
    fieldWidth c b ≤ h ∧ c * b ≤ h ∧ 3 * (b + 1) ≤ h ∧ b ≤ h := by
  unfold codeBits at hc
  rw [Nat.mul_assoc, Nat.add_mul c 1 b, one_mul] at hc
  unfold fieldWidth
  omega

/-- A single threshold works for all capped schedule values, addresses and suffixes. -/
theorem verification_budget (W : Tester) (c : ℕ) :
    ∃ N, ∀ h ≥ N, ∀ t ≤ Nat.log 2 (Nat.log 2 h),
      let b := sampleBits h t
      let w := fieldWidth c b
      let d := depthCap h t
      let s := 2 ^ (c * b)
      let p := 2 ^ (h ^ 60)
      2 ^ w ≤ p ∧ 2 ^ d ≤ p ∧ s ≤ p ∧ 2 ^ (3 * (b + 1)) ≤ p ∧ 2 ^ W.bits h ≤ p ∧
      (∀ m ≤ s, 2 ^ bfnwSeed (W.bits h) (m * w) ≤ p) ∧
      2 ^ codeBits c b ≤ p ∧ 2 ^ baseBits h t ≤ p ∧ 2 ^ b ≤ p ∧
      ∀ m ≤ s, ∀ u ≤ s, (m + 1) * (2 * (w * (2 * (u * w + 2 ^ d + 2) ^ 3 + 1)) + 1) ≤ p := by
  obtain ⟨N, sizes⟩ := size_cap W c
  obtain ⟨M, bounds⟩ := eventually_atTop.mp
    (eventually_depthCap_le.and (eventually_sampleBits_mul_le (100 * (c + 1))))
  refine ⟨max 32 (max N M), ?_⟩
  intro h hh t cap
  obtain ⟨big, rest⟩ := max_le_iff.mp hh
  obtain ⟨hN, hM⟩ := max_le_iff.mp rest
  obtain ⟨bits, seed⟩ := sizes h hN t cap
  obtain ⟨depth, code⟩ := bounds h hM
  have hd := depth t cap
  have hc : codeBits c (sampleBits h t) ≤ h := code t cap
  obtain ⟨hw, hs, ha, hb⟩ := code_components big hc
  have two : 2 * h ≤ h ^ 60 := linear_cap big (by omega)
  have one : h ≤ h ^ 60 := (show h ≤ 2 * h by omega).trans two
  have low {z : ℕ} (hz : z ≤ h) : 2 ^ z ≤ 2 ^ (h ^ 60) :=
    Nat.pow_le_pow_right Nat.two_pos (hz.trans one)
  refine ⟨low hw, low hd, low hs, low ha, Nat.pow_le_pow_right Nat.two_pos (bits.trans two), ?_,
    low hc, low ((base_le_sample h t).trans hb), low hb, ?_⟩
  · intro m hm
    have h55 : h ^ 55 ≤ h ^ 60 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.pow_le_pow_right Nat.two_pos ((seed m hm).trans h55)
  · intro m hm u hu
    have size := Nat.pow_le_pow_right Nat.two_pos hs
    exact bundle_length_le big (hm.trans size) (hu.trans size) hw hd

end Jet.Chain
