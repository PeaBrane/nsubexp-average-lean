import Front.Decrease
import Front.InitNode
import Front.ExactSelectors
import Front.Shape
import Front.NodeCost

namespace Front
open SumsOfProducts Finset Filter

variable {R : Type} [CommRing R]

/-- A full algebraic decomposition into one-word tables. In a branch the same
orientations work for all assignments of the outer prefixes. -/
def Tree : ℕ → {I X : Type} → [Fintype I] → [Fintype X] → (Points I X → R) → Prop
  | 0, I, _, _, _, f => Fintype.card I = 1 ∧ ∃ a : ℕ, 1 ≤ a ∧ Presented (Fin (2 ^ a)) a f
  | d+1, I, X, _, _, f =>
      ∃ (a l : ℕ) (S : Finset (Finset (Slots a)))
        (e : I ≃ Fin (2^d) × Bool) (v : X ≃ Fin (prefixWidth a) ⊕ Fin l)
        (u : Finset (Slots a) → Fin l → Bool),
        1 ≤ a ∧ S.card = 2 ^ prefixWidth a ∧
        ∀ q : Finset (Slots a) → Points (Fin (2^d) × Bool) (Fin (prefixWidth a)),
        ∃ A B D : Finset (Slots a) → Points (Fin (2^d)) (Fin l × Bool) → R,
          (∀ U, Tree d (A U)) ∧ (∀ V, Tree d (B V)) ∧ (∀ C ∈ S, Tree d (D C)) ∧
          ∀ C ∈ S, ∀ z, f (fun i x => decodePair (u C) (q C) z (e i) (v x)) =
            rebuild (fun U => A U z) (fun V => B V z) (D C z) C

theorem Presented.tree (d : ℕ) {I X J : Type} [Fintype I] [Fintype X] [Fintype J]
    {a s : ℕ} {f : Points I X → R} (h : Presented J s f)
    (hi : Fintype.card I = 2^d) (hj : Fintype.card J = 2^a) (ha : 1 ≤ a)
    (room : 2^14 * (2^d)^11 * a ≤ s) : Tree d f := by
  induction d generalizing I X J a s with
  | zero =>
    rw [Tree]
    have low : a ≤ s := by norm_num at room; omega
    have present := h.relabel (Equiv.refl I) (Equiv.refl X)
      (Fintype.equivFinOfCardEq hj)
    obtain ⟨g, hidden, eq⟩ := present
    refine ⟨by simpa using hi, a, ha, g, ?_, eq⟩
    intro j
    obtain ⟨U, hU, misses⟩ := hidden j
    exact ⟨U, low.trans hU, misses⟩
  | succ d ih =>
    rw [Tree]
    let r := prefixWidth a
    let l := Fintype.card X - r
    have t : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ' (2 : ℕ) d] at room
    obtain ⟨big, nextRoom⟩ := descend_omissions (2^d) a s t ha room
    have enough : s ≤ Fintype.card X := by
      have hp : 0 < Fintype.card J := by rw [hj]; positivity
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp hp
      obtain ⟨_, misses, _⟩ := h
      obtain ⟨U, hU, _⟩ := misses j
      exact hU.trans (card_le_univ U)
    have hr : r ≤ Fintype.card X := by
      change 8 * (a + r) ≤ s - r at big
      omega
    let e : I ≃ Fin (2^d) × Bool := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hi, pow_succ])
    let v : X ≃ Fin (prefixWidth a) ⊕ Fin l := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact (Nat.add_sub_of_le hr).symm)
    obtain ⟨W, S, size, good⟩ := exact_selectors a
    have size' : Fintype.card (↥S) = 2^r := (Fintype.card_coe _).trans size
    have small : S.card * Fintype.card (Fin (2 ^ a)) ≤ 2 ^ (a + r) := by
      rw [size, Fintype.card_fin, pow_add, mul_comm]
    obtain ⟨u, step⟩ := (h.relabel e v (Fintype.equivFinOfCardEq hj)).reduce S W good
      (b := a+r) (by rw [Fintype.card_fin]; exact big) small
    refine ⟨a, l, S, e, v, u, ha, size, fun q => ?_⟩
    obtain ⟨A, B, D, hA, hB, hD, eq⟩ := step q
    have first : Fintype.card (Fin (2 ^ a) × ↥S) = 2 ^ (a+r) := by
      rw [Fintype.card_prod, Fintype.card_fin, size', pow_add]
    have second : Fintype.card (Fin (2 ^ a) × ↥S × ↥S) = 2 ^ (a+2*r) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, size', two_mul,
        pow_add, pow_add]
    have large : 2^14 * (2^d)^11 * (a+2*r) ≤
        (s - Fintype.card (Fin (prefixWidth a))) / 4 := by
      rw [Fintype.card_fin]
      exact nextRoom
    have sm := (Nat.mul_le_mul_left (2^14 * (2^d)^11)
      (show a + r ≤ a + 2*r by omega)).trans large
    exact ⟨A, B, D,
      fun U => ih (hA U) (Fintype.card_fin _) first (by omega) sm,
      fun V => ih (hB V) (Fintype.card_fin _) first (by omega) sm,
      fun C hc => ih (hD C hc) (Fintype.card_fin _) second (by omega) large, eq⟩

end Front
