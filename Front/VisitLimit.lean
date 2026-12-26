import Front.Traversal
import Front.NodeTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def visitLimit (p N : ℕ) := 20 * (p + 1) + N * (2 * (p * (2 * (p + 1) + 1)) + 1)

theorem visitLimit_time :
    ComputableInPolyTime (fun z : ℕ × List ℕ ↦ visitLimit z.1 z.2.length)
      encWidthSetup encUnary := by
  have p := fst encUnary (encList encNat)
  have count := length_list' (snd encUnary (encList encNat))
  have width := unary_add' p (const 1)
  have label := unary_mul' p (unary_add' (unary_mul' (const 2) width) (const 1))
  have table := unary_mul' count (unary_add' (unary_mul' (const 2) label) (const 1))
  exact unary_add' (unary_mul' (const 20) width) table

theorem visitLimit_bound {X J : Type} [DecidableEq X] {a n p d N : ℕ}
    (e : J ≃ Fin (2^a)) (c : X ≃ Fin n) (U : J → Finset X) (b : Bool)
    (hd : d ≤ p) (ha : a ≤ n) (hn : n ≤ p) (he : 2^a ≤ N) :
    (encVisit ((b,d),nodeInput e c U)).length ≤ visitLimit p N := by
  have label (s : SubsetLabel) (hs : s ∈ orderedSets e c U) :
      (encSubsetLabel s).length ≤ p * (2 * (p + 1) + 1) := by
    rw [orderedSets, serial_keys] at hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    have len : (orderedLabel c (U j)).length ≤ p := by
      rw [orderedLabel, labelSet, List.length_map]
      exact (List.length_filter_le _ _).trans ((serial_length c id).le.trans hn)
    have entry (i : ℕ) (hi : i ∈ orderedLabel c (U j)) : (encNat i).length ≤ p + 1 := by
      unfold orderedLabel labelSet at hi
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
      have small : (c x).val < 2 ^ p := lt_of_le_of_lt ((c x).isLt.le.trans hn) Nat.lt_two_pow_self
      have bound := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow small
      omega
    exact (length_encList_le encNat _ entry).trans (Nat.mul_le_mul_right _ len)
  have count : (orderedSets e c U).length ≤ N := by
    rw [orderedSets, serial_length]
    exact he
  have table : (encLabels (orderedSets e c U)).length ≤
      N * (2 * (p * (2 * (p + 1) + 1)) + 1) :=
    (length_encList_le encSubsetLabel _ label).trans (Nat.mul_le_mul_right _ count)
  have bit : (encBool b).length ≤ 1 := by cases b <;> decide
  simp only [encVisit, nodeInput, encNodeInput, Cslib.Encoding.length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate, visitLimit]
  omega

end Front
