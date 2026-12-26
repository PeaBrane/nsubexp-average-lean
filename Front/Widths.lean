import Front.Reader

/-! Binary widths of bounded counters on arbitrary inputs. -/

namespace Front

open Cslib Cslib.Encoding Turing.MultiTapeTM

private theorem volume_bound (u : Input) : volumeIn u + 1 ≤ 2 ^ (widthIn u + 1) := by
  have hw : u.2.length < 2 ^ widthIn u :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold widthIn; omega))
  have hc : certBits u.1.length ≤ 2 ^ widthIn u := by
    unfold certBits widthIn
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [volumeIn, Nat.pow_add_one]
  omega

private theorem bounded_size {f : Input → ℕ} (h : Bounded widthIn volumeIn f) :
    Narrow widthIn (fun x ↦ Nat.size (f x)) := by
  obtain ⟨d, hd⟩ := h
  have base : Narrow widthIn (fun x ↦ widthIn x + 2) := ⟨1, fun _ ↦ by rw [pow_one]⟩
  have head : Narrow widthIn (fun x ↦ widthIn x + 1) := base.mono fun _ ↦ Nat.le_succ _
  refine (head.add (base.pow d)).mono fun x ↦ ?_
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact (hd x).trans_lt ((Nat.mul_le_mul_right _ (volume_bound x)).trans_lt
    (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _)))

theorem Bounded.log_width {f : Input → ℕ} (h : Bounded widthIn volumeIn f) :
    Narrow widthIn (fun x ↦ Nat.log2 (f x + 1)) := by
  refine (bounded_size h).mono fun x ↦ ?_
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le (Nat.succ_ne_zero (f x))).trans (Nat.succ_le_of_lt (Nat.lt_size_self _)))

theorem Bounded.nat_width {f : Input → ℕ} (h : Bounded widthIn volumeIn f) :
    Narrow widthIn (fun x ↦ (encNat (f x)).length) := by
  simpa only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using bounded_size h

end Front
