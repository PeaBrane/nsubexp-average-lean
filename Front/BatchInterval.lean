import Front.BatchPair

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- A bounded interval forms a batch since no index needs more bits than its endpoint. -/
theorem batch_interval {n : TableInput → ℕ} (run : FromTable encNat n)
    (size : Bounded tableWidth tableVolume n) :
    Batch encNat (fun v ↦ List.range (n v)) := by
  have bits : Narrow tableWidth (fun v ↦ (encNat (n v)).length) := by
    simpa only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using size.table_size
  refine ⟨run.range size bits, bits.mono fun v ↦ ?_⟩
  apply listMax_le
  intro i hi
  exact length_encNat_mono (List.mem_range.mp hi).le

end Front
