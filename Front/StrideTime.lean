import Front.ParallelPass
import Front.StrideSequence
import Front.StrideWidth

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem prodStep_time :
    Fast (passWidth encCell encNat) (passVolume encCell encNat)
      (encProd (encList encCell) encNat) (encList encCell)
      (fun u => prodStep u.1 u.2) := by
  have read : ComputableInPolyTime (fun v : ℕ × SignedCell => v.2.1 + v.1)
      (encProd encNat encCell) encNat :=
    binary_add' (snd encNat encCell).fst' (fst encNat encCell)
  have op : ComputableInPolyTime (fun v : SignedCell × SignedCell => timesCell v.1 v.2)
      (encProd encCell encCell) encCell :=
    (fst encCell encCell).fst'.prod (signedMul_time (fst encCell encCell).snd'
      (snd encCell encCell).snd')
  exact oneReadPass encCell encNat noCell read op

theorem batch_products {xs : TableInput → List SignedCell} (hx : Batch encCell xs) :
    Batch encCell (fun v => (passStrides v.1).foldl prodStep (xs v)) := by
  have steps := (meta_fast.poly meta_narrow passStrides_time).1
  have len := table_list_bound hx.1
  have lg : Narrow tableWidth (fun v => Nat.log2 ((xs v).length + (xs v).length + 1)) := by
    refine (len.add len).table_size.mono fun v => ?_
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_of_lt (Nat.lt_size_self _)))
  exact ⟨passes_preserving_size encCell encNat (step := prodStep) hx.1 steps hx.2
    passStrides_width passStrides_count lg prodStep_time (fun ts ys => (prodSteps_size ts ys).le)
    prodSteps_length prodSteps_cellMax, hx.2.mono (fun _ => prodSteps_cellMax _ _)⟩

end Front
