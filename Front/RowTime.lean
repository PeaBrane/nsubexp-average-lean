import Front.MapWidth
import Front.Shape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic

/-! The output count is computed from the input. The number of entries
includes every assignment to the bits outside the designated words. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM SumsOfProducts Filter

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem block_time : ComputableInPolyTime blockCount encUnary encUnary := by
  have h := (unary_div_const 64).comp unary_log_two
  apply two_pow_unary (f := fun n => Nat.log 2 n / 64) h
  apply (PolyBounded.self.add (.const 1)).mono
  intro n
  simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  cases n with
  | zero => decide
  | succ n =>
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _)).trans
      ((Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)).trans (Nat.le_succ _))

namespace Source
variable (S : Source)

def entries (x : List Bool) := 2 ^ shaved (S.width x)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem entries_time : ComputableInPolyTime S.entries encBits encNat := by
  have width : ComputableInPolyTime S.width encBits encUnary :=
    unary_add' length_bits (unary_mul' (const S.c)
      (unary_log_two.comp (unary_add' length_bits (const 2))))
  exact binary_two_pow.comp (unary_sub' width ((unary_pow 2).comp (block_time.comp width)))

theorem entries_bound : Bounded widthIn volumeIn (fun u => S.entries u.1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slice_budget S.c 0)
  refine ⟨N + S.c * (N + 2), fun u => ?_⟩
  by_cases big : N ≤ u.1.length
  · have le := hN u.1.length big (S.width u.1) (S.length_le _) le_rfl
    rw [pow_zero, mul_one] at le
    apply le_trans (b := volumeIn u + 1)
    · exact le.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
    · exact Nat.le_mul_of_pos_right _ (by positivity)
  · have hw : S.width u.1 ≤ N + S.c * (N + 2) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul_left _
        ((Nat.log_le_self 2 (u.1.length + 2)).trans (by omega)))
    have hc : shaved (S.width u.1) ≤ N + S.c * (N + 2) := (Nat.sub_le _ _).trans hw
    exact ((Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ widthIn u + 2) _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem entries_count {x : List Bool} (h : Fits (S.width x)) :
    S.entries x = Fintype.card (Extra (S.width x)) * Fintype.card (Words (S.width x)) := by
  rw [chunk_volume h, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rfl

end Source
end Front
