import Jet.Setup

/-! A single sample and depth scale for all the verifier's addresses. -/

namespace Jet.Chain

private theorem size_of_pow {m x : ℕ} (hm : m ≤ 2 ^ x) : logSize m ≤ x + 1 := by
  have h := Nat.log_mono_right (b := 2) hm
  rw [Nat.log_pow Nat.one_lt_two] at h
  exact Nat.succ_le_succ h

private theorem succ_pow {m x : ℕ} (hm : m ≤ 2 ^ x) : m + 1 ≤ 2 ^ (x + 1) := by
  rw [pow_succ]
  have hp : 1 ≤ 2 ^ x := Nat.two_pow_pos _
  omega

private theorem tester_size (W : Tester) {h x : ℕ} (hc : W.c ≤ h) (hx : logSize h ≤ x) :
    logSize (W.bits h) ≤ 2 * x + 3 := by
  have hb : W.bits h ≤ (h + 2) * (h + 2) := by
    calc
      W.bits h ≤ (h + 2) + (h + 1) * (h + 2) :=
        Nat.add_le_add (by omega : h ≤ h + 2) (Nat.mul_le_mul (by omega : W.c ≤ h + 1)
          (Nat.log_le_self 2 (h + 2)))
      _ = _ := by
        rw [Nat.add_comm (h + 2)]
        exact (Nat.succ_mul (h + 1) (h + 2)).symm
  have hh : h + 1 ≤ 2 ^ logSize h := Nat.lt_pow_succ_log_self Nat.one_lt_two h
  have hpow : W.bits h ≤ 2 ^ ((logSize h + 1) + (logSize h + 1)) := by
    rw [pow_add (2 : ℕ) (logSize h + 1) (logSize h + 1)]
    exact hb.trans (Nat.mul_le_mul (succ_pow hh) (succ_pow hh))
  have := size_of_pow hpow
  omega

private theorem field_room (x : ℕ) :
    8 * (2 ^ x) ^ 2 ≤ 2 ^ (2 * x + 4) ∧ 2 ^ x + 2 ≤ 2 ^ (2 * x + 4) := by
  rw [← pow_mul, Nat.mul_comm x 2, pow_add, Nat.mul_comm 8]
  refine ⟨Nat.mul_le_mul_left _ (by decide : 8 ≤ 2 ^ 4), ?_⟩
  have h : 2 ^ x ≤ 2 ^ (2 * x) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hp : 1 ≤ 2 ^ x := Nat.two_pow_pos _
  rw [show (2 : ℕ) ^ 4 = 16 by decide]
  omega

private theorem terminal_room {m x d : ℕ} (hm : m ≤ 2 ^ x)
    (hd : 1000000000 * (x + 1) ≤ d) :
    6 * bitsCost (2 * x + 4) + parityCost m ≤ d := by
  have h := (parity_le m).trans (Nat.mul_le_mul_left 1000 (size_of_pow hm))
  unfold bitsCost
  omega

private theorem small_room (W : Tester) {h x m B d : ℕ} (hm : m ≤ 2 ^ x)
    (hw : logSize (W.bits h) ≤ 2 * x + 3) (hB : 1000000000 * (x + 1) ≤ B) :
    SmallTest W h (2 * x + 4) (2 ^ x) m d (d + B) := by
  have ma := (all_le (m + 1)).trans (Nat.mul_le_mul_left 1000 (size_of_pow (succ_pow hm)))
  have sp := (parity_le (2 ^ x + 1)).trans
    (Nat.mul_le_mul_left 1000 (size_of_pow (succ_pow (le_refl (2 ^ x)))))
  have hp : m * (2 * x + 4) ≤ 2 ^ (x + (2 * x + 4)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hm Nat.lt_two_pow_self.le
  have recon := (recon_le (W.bits h) (m * (2 * x + 4))).trans
    (Nat.mul_le_mul_left 100000 (Nat.add_le_add hw (size_of_pow hp)))
  unfold SmallTest testCost roundCost bitsCost
  omega

private theorem odd_sum_room (x : ℕ) :
    x + 1 + (2 * x + 4 + 1) + (x + 1) + (bitsCost (2 * x + 4) + 1) + 1 ≤
      1000 * (x + 1) := by
  unfold bitsCost
  omega

private theorem odd_cost_room {u x d : ℕ} (hu : u ≤ 2 ^ x)
    (hd : 1000000000 * (x + 1) ≤ d) :
    1000000 * (logSize u + logSize (2 * x + 4) + logSize (2 ^ x) +
      (bitsCost (2 * x + 4) + 1) + 1) ≤ d := by
  have h₁ := size_of_pow hu
  have h₂ : logSize (2 * x + 4) ≤ 2 * x + 4 + 1 := size_of_pow Nat.lt_two_pow_self.le
  have h₃ := size_of_pow (le_refl (2 ^ x))
  have total := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
  have full := Nat.add_le_add_right (Nat.add_le_add_right total (bitsCost (2 * x + 4) + 1)) 1
  refine (Nat.mul_le_mul_left 1000000 (full.trans (odd_sum_room x))).trans ?_
  rw [← Nat.mul_assoc]
  exact hd

theorem good_scale (W : Tester) {h c t K : ℕ} (pos : 0 < c) (big : spread W c ≤ K)
    (hh : K ≤ h) (ht : K ≤ t) :
    let b := sampleBits h t
    let d := depthCap h t
    GoodScale W h b d (d + K * (b + logSize h)) (2 * (c * b) + 4) (2 ^ (c * b)) := by
  unfold spread at big
  have tp : 0 < t := by omega
  have lp : 0 < logSize h := Nat.succ_pos _
  have bp : 0 < baseBits h t := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 128) tp) lp
  let b := sampleBits h t
  have hb : 30000000 ≤ b := (show 30000000 ≤ t by omega).trans (Nat.le_mul_of_pos_right t bp)
  have hx : logSize h ≤ c * b := by
    have h₁ : logSize h ≤ baseBits h t :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 128) tp)
    have h₂ : baseBits h t ≤ b := Nat.le_mul_of_pos_left _ tp
    exact (h₁.trans h₂).trans (Nat.le_mul_of_pos_left b pos)
  have room : 1000000000 * (c * b + 1) ≤ K * b := by
    have hk : 1000000000 * (c + 1) ≤ K := by omega
    have hkb := Nat.mul_le_mul_right b hk
    rw [Nat.mul_assoc, Nat.add_mul, one_mul] at hkb
    omega
  have hd : 1000000000 * (c * b + 1) ≤ depthCap h t :=
    room.trans (Nat.mul_le_mul_right b ht)
  have hB := room.trans (Nat.mul_le_mul_left K (Nat.le_add_right b (logSize h)))
  have hw := tester_size W (by omega : W.c ≤ h) hx
  obtain ⟨q, sites⟩ := field_room (c * b)
  exact ⟨q, sites, fun _ hm ↦ terminal_room hm hd, fun _ hm ↦ small_room W hm hw hB,
    fun _ hu ↦ odd_cost_room hu hd, hb⟩

end Jet.Chain
