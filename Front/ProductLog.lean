import Front.ProductSetup

namespace Front

open Cslib

theorem prodWidth_ge (v : ProductInput) : v.1.1 ≤ prodWidth v := by
  simp only [prodWidth, encHeader, Cslib.Encoding.length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  omega

theorem Bounded.prod_size {g : ProductInput → ℕ} (h : Bounded prodWidth prodVolume g) :
    Narrow prodWidth (fun v ↦ Nat.size (g v)) := by
  have vol (v : ProductInput) : prodVolume v + 1 ≤ 2 ^ (prodWidth v + 1) := by
    have a : v.2.length < 2 ^ prodWidth v :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    have b : 2 ^ shaved v.1.1 ≤ 2 ^ prodWidth v :=
      Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (prodWidth_ge v))
    rw [prodVolume, Nat.pow_add_one]
    omega
  obtain ⟨d, hd⟩ := h
  have base : Narrow prodWidth (fun v ↦ prodWidth v + 2) := ⟨1, fun _ ↦ by rw [pow_one]⟩
  have one : Narrow prodWidth (fun v ↦ prodWidth v + 1) := base.mono fun _ ↦ Nat.le_succ _
  refine (one.add (base.pow d)).mono fun v ↦ ?_
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact (hd v).trans_lt ((Nat.mul_le_mul_right _ (vol v)).trans_lt
    (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _)))

theorem Bounded.prod_log {g k : ProductInput → ℕ} (hg : Bounded prodWidth prodVolume g)
    (hk : Bounded prodWidth prodVolume k) :
    Narrow prodWidth (fun v ↦ Nat.log2 (g v + k v + 1)) := by
  refine (hg.add hk).prod_size.mono fun v ↦ ?_
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_of_lt (Nat.lt_size_self _)))

end Front
