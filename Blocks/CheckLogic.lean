import Blocks.Check

namespace Delay

open Complexity

theorem check_sound {H : Lang} {A : TuringMachine} {a c : ℕ} (ha : recognizes A a c H)
    (M : TuringMachine) {z w : List Bool} (yes : checkWord M A a c z w) :
    z ∈ padded H (guard M) := by
  obtain ⟨m, hm, eq, ok, q, _, hq, l, _, bound, out⟩ := yes
  subst q
  have len : (z.take m).length = m := List.length_take_of_le hm.le
  refine ⟨z.take m, ?_, eq, ?_, (ha (z.take m)).mpr ?_⟩
  · rwa [len]
  · rwa [len]
  · rw [len]
    exact ⟨w.take l, (List.length_take_le l w).trans bound, out⟩

theorem check_complete {H : Lang} {A : TuringMachine} {a c : ℕ} (ha : recognizes A a c H)
    (M : TuringMachine) {z x : List Bool} (lt : x.length < z.length)
    (eq : z = pack x z.length) (ok : guard M z.length x.length) (hx : x ∈ H) :
    ∃ w : List Bool, w.length = (c + 1) * 2 ^ (x.length ^ a) + c ∧ checkWord M A a c z w := by
  have hz : z.take x.length = x := by
    rw [eq, pack, List.append_assoc, List.take_left]
  obtain ⟨u, hu, out⟩ := (ha x).mp hx
  let q : ℕ := 2 ^ (x.length ^ a)
  let n := (c + 1) * q + c
  have hn : n = c * q + q + c := by
    unfold n
    rw [Nat.add_mul, Nat.one_mul]
  change u.length ≤ c * q + c at hu
  have fits : u.length ≤ n := by
    rw [hn]
    exact hu.trans (Nat.add_le_add_right (Nat.le_add_right _ q) _)
  let w := u ++ List.replicate (n - u.length) false
  have hw : w.length = n := by
    unfold w
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le fits]
  refine ⟨w, hw, x.length, lt, ?_, ok, q, ?_, rfl, u.length, ?_, hu, ?_⟩
  · rwa [hz]
  · rw [hw, hn]
    exact Nat.lt_succ_of_le ((Nat.le_add_left q (c*q)).trans (Nat.le_add_right _ c))
  · rw [hw]
    exact Nat.lt_succ_of_le fits
  · have recover : w.take u.length = u := List.take_left
    rw [hz, recover]
    exact out

end Delay
