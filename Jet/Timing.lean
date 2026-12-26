import Blocks.Delay

namespace Jet

open Complexity Filter

/-- A single globally sound verifier suffices for every root-time bound.
Only members need an admissible parameter. Invalid lengths can have none. -/
theorem nsubexp_of_slow {L : Lang} {G : ℕ → ℕ → Prop} {V : TuringMachine} {a b : ℕ}
    (slow : Delay.slow G)
    (sound : ∀ z w : List Bool, ∀ t : ℕ, V.Outputs (encode (z, w)) [true] t → z ∈ L)
    (complete : ∀ z : List Bool, z ∈ L → ∃ m : ℕ, G z.length m ∧
      ∃ w : List Bool, w.length ≤ (z.length + 2 ^ (m ^ a) + 2) ^ b ∧
        V.Outputs (encode (z, w)) [true] ((z.length + 2 ^ (m ^ a) + 2) ^ b)) :
    L ∈ Delay.NSUBEXP := by
  classical
  -- At exceptional lengths G may allow unbounded m. Choose one time per word.
  have accepts (z : List Bool) : ∃ t : ℕ, z ∈ L →
      ∃ w : List Bool, w.length ≤ t ∧ V.Outputs (encode (z, w)) [true] t := by
    by_cases hz : z ∈ L
    · obtain ⟨m, _, ok⟩ := complete z hz
      exact ⟨(z.length + 2 ^ (m ^ a) + 2) ^ b, fun _ => ok⟩
    exact ⟨0, fun h => (hz h).elim⟩
  choose time witness using accepts
  let cap (n : ℕ) := Finset.univ.sup (fun x : Fin n → Bool => time (List.ofFn x))
  have bounded (z : List Bool) : time z ≤ cap z.length := by
    have eq : List.ofFn z.get = z := by
      apply List.ext_getElem
      · exact List.length_ofFn
      intro i _ _
      simp
    exact (congrArg time eq.symm).le.trans
      (Finset.le_sup (f := fun x : Fin z.length → Bool => time (List.ofFn x))
        (Finset.mem_univ z.get))
  intro r hr
  obtain ⟨N, large⟩ := eventually_atTop.1 (Delay.scale_time slow a b r hr)
  let c := (Finset.range N).sup cap + 1
  refine ⟨V, c, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    by_cases big : N ≤ z.length
    · obtain ⟨m, ok, w, len, out⟩ := complete z hz
      have h := (large z.length big m ok).trans
        (Nat.le_mul_of_pos_left _ (show 0 < c from Nat.succ_pos _))
      exact ⟨w, len.trans (h.trans (Nat.le_add_right _ _)),
        Delay.outputs_mono out (h.trans (Nat.le_add_right _ _))⟩
    obtain ⟨w, len, out⟩ := witness z hz
    have h : time z ≤ c := (bounded z).trans
      ((Finset.le_sup (f := cap) (Finset.mem_range.mpr (lt_of_not_ge big))).trans (Nat.le_succ _))
    exact ⟨w, len.trans (h.trans (Nat.le_add_left _ _)),
      Delay.outputs_mono out (h.trans (Nat.le_add_left _ _))⟩
  · rintro ⟨w, _, out⟩
    exact sound z w _ out

end Jet
