import Front.RawProgram
import Front.ChildCorrect

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem childLimit_bound {I X J : Type} [Fintype I] [Fintype X] {d n m k D p N B : ℕ}
    {net : Network I X J} {i : I ≃ Fin (2^d)} {c : X ≃ Fin n}
    {keys : net.Key ≃ Fin m} {out : Points I X ≃ Fin k} {code : ChildCode}
    (good : ChildCorrect net D i c keys out code)
    (small : 2^d * n ≤ D) (dp : D ≤ p) (count : 2^D ≤ N)
    (width : widthFactor d ≤ B) (depth : depthLimit D d ≤ B) :
    m ≤ B*N ∧ (encChildCode code).length ≤ childLimit p N B := by
  obtain ⟨input, labels, len, ⟨keyWidth, _, rowWidth⟩, _⟩ := good
  have card := points_count i c
  rw [Nat.card_congr out, Nat.card_fin] at card
  have kn : k ≤ N := card.le.trans ((Nat.pow_le_pow_right (by decide) small).trans count)
  have cap := Nat.mul_le_mul width kn
  have hm := keyWidth.trans cap
  have rows := rowCode_bound (len.trans depth) (rowWidth.mono cap)
  have label (s : SubsetLabel) (hs : s ∈ code.1.2) :
      (encSubsetLabel s).length ≤ labelLimit p := by
    rw [labels, serial_keys] at hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
    exact pointLabel_size i c x (small.trans dp)
  have size : code.1.2.length ≤ N := by
    rw [labels, serial_length]
    exact kn
  have table : (encLabels code.1.2).length ≤ N * (2 * labelLimit p + 1) :=
    (length_encList_le encSubsetLabel _ label).trans (Nat.mul_le_mul_right _ size)
  refine ⟨hm, ?_⟩
  simp only [encChildCode, Cslib.Encoding.length_encProd, Turing.MultiTapeTM.encUnary_apply,
    List.length_replicate, input, childLimit]
  omega

end Front
