import Front.SumWindow
import Front.SumTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem sumRegs_total (b n d : ℕ) (xs : List ℕ) (room : n ≤ 2^d) :
    (↑(((sumRegs b n d xs).getD 0 emptyReg).2.2) : ZMod (2^b)) =
      ∑ i : Fin n, (xs.getD i.val 0 : ZMod (2^b)) := by
  rw [sumRegs_window, ← Finset.sum_filter]
  have cut : (Finset.range (2^d)).filter (fun i => 0 + i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [cut, Finset.sum_range]
  simp only [Nat.zero_add]

/-- The reduction needs only the first register after the last pass. -/
def zeroReg (z : (ℕ × ℕ) × SumReg) :=
  decide (z.2.2.2 % 2 ^ sumBits z.1 < 1)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem zeroReg_time :
    ComputableInPolyTime zeroReg (encProd encHeader encSumReg) encBool := by
  have s := snd encHeader encSumReg
  unfold encSumReg at s
  have width := sumBits_time.comp (fst encHeader encSumReg)
  exact binary_lt' (binary_mod_two_pow s.snd'.snd' width) (const 1)

def sumTest (xs : ProductInput → List ℕ) (v : ProductInput) : Bool :=
  zeroReg (v.1,(sumRegs (sumBits v.1) (sumCount v.1) (sumDepth v.1) (xs v)).getD 0 emptyReg)

theorem sumTest_time {xs : ProductInput → List ℕ} (run : ProductBatch encNat xs) :
    ProductTime (sumTest xs) := by
  obtain ⟨get, small⟩ := (sumRegs_time run).first emptyReg
  exact ((header_fast.prod get).poly (narrow_prod header_narrow small) zeroReg_time).1

theorem sumTest_eq (xs : ProductInput → List ℕ) (v : ProductInput) :
    sumTest xs v = true ↔
      ∑ i : Fin (sumCount v.1), ((xs v).getD i.val 0 : ZMod (2 ^ sumBits v.1)) = 0 := by
  rw [← sumRegs_total _ _ _ _ (sumCount_le v.1), ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  simp only [sumTest, zeroReg, decide_eq_true_eq, Nat.lt_one_iff]

end Front
