import Front.RawProgram
import Front.RecordSize
import Front.PointLeaf

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

private theorem rawProduct_bound {p : ℕ} (r : ReadProduct RawSlot)
    (count : r.slots.length ≤ p) (entry : ∀ s ∈ r.slots, (encRawSlot s).length ≤ slotLimit p) :
    (encRawProduct (encodeReads r)).length ≤ 3 + p * (2 * slotLimit p + 1) := by
  have slots : (encodeReads r).2 = r.slots := by cases r <;> rfl
  have bit (b : Bool) : (encBool b).length ≤ 1 := by cases b <;> decide
  rw [encRawProduct, Cslib.Encoding.length_encProd, slots]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bit _)) 1)
    ((length_encList_le encRawSlot _ entry).trans (Nat.mul_le_mul_right _ count))

theorem rawLimit_bound {I X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    {d a n m p N B : ℕ} {U : J → Finset X} (tree : Schedule d I X J U)
    (i : I ≃ Fin (2 ^ d)) (c : X ≃ Fin n) (e : J ≃ Fin (2 ^ a)) (keys : tree.network.Key ≃ Fin m)
    (hm : m ≤ B * N) (hp : 2 ^ d ≤ p) (ha : a ≤ p) (small : 2 ^ d * n ≤ p) :
    (encRawTable (rawSerial tree i c e keys)).length ≤ rawLimit p N B := by
  have slot (j : J) (u : I) (z : Points I X) :
      (encRawSlot (rawRequest i c e j u z)).length ≤ slotLimit p := by
    have term := length_encNat_le_of_lt_two_pow (e j).isLt
    have lt : (i u).val < 2 ^ p := lt_of_le_of_lt ((i u).isLt.le.trans hp) Nat.lt_two_pow_self
    have player := length_encNat_le_of_lt_two_pow lt
    have label := pointLabel_size i c z small
    simp only [encRawSlot, rawRequest, Cslib.Encoding.length_encProd, slotLimit, labelLimit]
    omega
  have entry (r : RawProduct) (hr : r ∈ rawSerial tree i c e keys) :
      (encRawProduct r).length ≤ 3 + p * (2 * slotLimit p + 1) := by
    rw [rawSerial, serial_keys] at hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    apply rawProduct_bound
    · exact (tree.requests_match (rawRequest i c e) (fun _ ↦ (0 : ℤ)) k).1.trans hp
    · exact tree.requests_all (rawRequest i c e) (fun s ↦ (encRawSlot s).length ≤ slotLimit p)
        slot k
  have count : (rawSerial tree i c e keys).length ≤ B * N := by
    rw [rawSerial, serial_length]
    exact hm
  exact (length_encList_le encRawProduct _ entry).trans (Nat.mul_le_mul_right _ count)

end Front
