import Blocks.Guard
import Blocks.Wire
import Blocks.Suffix

/-! Transfer from a hard language to a single padded language. The two uniform
machine obligations are explicit. -/

namespace Delay

open Filter Complexity

/-- A single language, with no external inputs, in every root-time class. -/
def NSUBEXP : Set Lang :=
  {L | ∀ r : ℕ, 1 ≤ r →
    L ∈ NTIME (fun n ↦ 2 ^ (Nat.findGreatest (fun z ↦ z ^ r ≤ n) n))}

/-- The reporter alone suffices for the circuit lower bound. -/
theorem padded_hard {H : Lang} (h : H ∉ NC 1) {M : TuringMachine}
    (correct : reports H M) : padded H (guard M) ∉ NC 1 := by
  rintro ⟨c, hi⟩
  obtain ⟨N, large⟩ := eventually_atTop.1 hi
  let k := N + 2*c + 2
  obtain ⟨m, ⟨hm, bad⟩, go⟩ := first_slice h correct k
  obtain ⟨lt, size, depth⟩ := project_bound hm (show 2 ≤ k by unfold k; omega)
    (show 2*c ≤ k by unfold k; omega)
  have enough : N ≤ m ^ k := calc
    N ≤ k := by unfold k; omega
    _ ≤ 2 ^ k := Nat.lt_two_pow_self.le
    _ ≤ m ^ k := Nat.pow_le_pow_left hm k
  obtain ⟨b, recover⟩ := pinned (H := H) lt go
  have small := fix_suffix (large (m ^ k) enough) lt.le b
  rw [recover] at small
  exact bad (in_size_mono small size depth)

/-- A bounded verifier for padded words. The time bound is in terms of the
payload length. Soundness must hold for arbitrary witnesses and stopping times. -/
def verifier (H : Lang) (G : ℕ → ℕ → Prop) (V : TuringMachine) (a b : ℕ) : Prop :=
  (∀ z w : List Bool, ∀ t : ℕ, V.Outputs (encode (z, w)) [true] t → z ∈ padded H G) ∧
  ∀ z x : List Bool, x.length < z.length → z = pack x z.length →
    G z.length x.length → x ∈ H →
    let t := (z.length + 2 ^ (x.length ^ a) + 2) ^ b
    ∃ w : List Bool, w.length ≤ t ∧ V.Outputs (encode (z, w)) [true] t

theorem padded_subexp {H : Lang} {G : ℕ → ℕ → Prop} (h : slow G)
    {V : TuringMachine} {a b : ℕ} (hv : verifier H G V a b) : padded H G ∈ NSUBEXP := by
  intro r hr
  obtain ⟨N, large⟩ := eventually_atTop.1 (scale_time h a b r hr)
  let c := (N + 2 ^ (N ^ a) + 2) ^ b + 1
  refine ⟨V, c, fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, lt, eq, ok, hx⟩
    obtain ⟨w, len, out⟩ := hv.2 z x lt eq ok hx
    have bound : (z.length + 2 ^ (x.length ^ a) + 2) ^ b ≤
        c * 2 ^ (Nat.findGreatest (fun u ↦ u ^ r ≤ z.length) z.length) + c := by
      by_cases big : N ≤ z.length
      · refine (large z.length big x.length ok).trans ?_
        exact (Nat.le_mul_of_pos_left _ (show 0 < c by unfold c; omega)).trans
          (Nat.le_add_right _ _)
      · have power : 2 ^ (x.length ^ a) ≤ (2 : ℕ) ^ (N ^ a) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _)
        have small : (z.length + 2 ^ (x.length ^ a) + 2) ^ b ≤ c := by
          unfold c
          exact (Nat.pow_le_pow_left (by omega) b).trans (Nat.le_succ _)
        exact small.trans (Nat.le_add_left _ _)
    exact ⟨w, len.trans bound, outputs_mono out bound⟩
  · rintro ⟨w, _, out⟩
    exact hv.1 z w _ out

/-- Both conclusions refer to the very same padded language. -/
theorem delayed_padding {H : Lang} (h : H ∉ NC 1) {M V : TuringMachine} {a b : ℕ}
    (search : reports H M) (run : verifier H (guard M) V a b) :
    ∃ L ∈ NSUBEXP, L ∉ NC 1 :=
  ⟨padded H (guard M), padded_subexp (guard_slow h search) run, padded_hard h search⟩

end Delay
