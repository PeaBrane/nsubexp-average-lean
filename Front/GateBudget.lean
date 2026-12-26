import Front.GateBounds

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem GateSize.budget {g : GateBuilder} (h : GateSize g) : LaneBudget (generateGates g) := by
  obtain ⟨d,size⟩ := h
  have bits := gateWord_bound d
  have b := (header_fast.poly header_narrow sumBits_time).2
  have q := (header_fast.poly header_narrow lane_free_time).2
  have head := (((Narrow.two _).mul b).add (Narrow.one _)).add
    ((((Narrow.two _).mul q).add (Narrow.one _)).add bits)
  have gate := (Narrow.const prodWidth 9).add
    ((((Narrow.two _).mul bits).add (Narrow.one _)).add bits)
  refine ⟨(gateDepth_bound d).mono fun v => ?_, (head.add gate).mono fun v => ?_,
    (gateCells_bound d).mono fun v => ?_⟩
  · rw [generateGates, prepareGates, List.length_map]
    exact (size v.1.1 v.1.2).1
  · apply listMax_le
    intro l hl
    obtain ⟨gs,hgs,rfl⟩ := List.mem_map.mp hl
    obtain ⟨len,inputs⟩ := (size v.1.1 v.1.2).2 gs hgs
    apply Nat.add_le_add
    · simp only [arrange, encLaneHeader, Cslib.Encoding.length_encProd]
      exact Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (length_encNat_mono (Nat.mul_le_mul_right _ len)))
    · apply listMax_le
      intro a ha
      obtain ⟨l,r⟩ := inputs a ha
      rw [encLaneGate, Cslib.Encoding.length_encProd, signed_width, Cslib.Encoding.length_encProd]
      exact Nat.add_le_add le_rfl (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left 2
          (length_encNat_mono (l.trans (gateCells_ge d v)))) le_rfl)
        (length_encNat_mono (r.trans (gateCells_ge d v))))
  · apply listMax_le
    intro l hl
    obtain ⟨gs,hgs,rfl⟩ := List.mem_map.mp hl
    exact Nat.mul_le_mul_right _ ((size v.1.1 v.1.2).2 gs hgs).1

end Front
