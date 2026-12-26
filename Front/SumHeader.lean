import Front.SumRegisters

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem sumDepth_time : ComputableInPolyTime sumDepth encHeader encUnary :=
  unary_add' (fst encUnary encUnary) (snd encUnary encUnary)

theorem sumBits_time : ComputableInPolyTime sumBits encHeader encUnary := by
  have sq := (unary_pow 2).comp (block_time.comp (fst encUnary encUnary))
  exact unary_add' (unary_add' sumDepth_time (unary_mul' (const 4) sq)) (const 4)

theorem sumCount_time : ComputableInPolyTime sumCount encHeader encNat := by
  have p := fst encUnary encUnary
  have width := unary_sub' p ((unary_pow 2).comp (block_time.comp p))
  exact binary_mul' (unary_to_binary.comp (snd encUnary encUnary)) (binary_two_pow.comp width)

theorem sumStrides_time : ComputableInPolyTime sumStrides encHeader (encList encNat) := by
  have stride : ComputableInPolyTime (fun t : ℕ × ℕ ↦ 2 ^ t.2 * t.1)
      (encProd encNat encUnary) encNat :=
    binary_mul' (binary_two_pow.comp (snd encNat encUnary)) (fst encNat encUnary)
  exact ComputableInPolyTime.mapWith stride (const 1)
    (ComputableInPolyTime.range.comp sumDepth_time)

theorem sumCount_bound : Bounded prodWidth prodVolume (fun v ↦ sumCount v.1) := by
  refine ⟨1, fun v ↦ ?_⟩
  simp only [sumCount, pow_one]
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul
  · exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  · simp only [prodWidth, encHeader, Cslib.Encoding.length_encProd,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
    omega

theorem sumCount_le (h : ℕ × ℕ) : sumCount h ≤ 2 ^ sumDepth h := by
  rw [sumCount, sumDepth, Nat.add_comm, Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

end Front
