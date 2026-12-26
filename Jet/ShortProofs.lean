import Blocks.Raw
import Jet.Qualitative

namespace Jet

open Complexity

def recognized (P : List Bool × List Bool → Prop) : Lang := {z | ∃ w, P (z,w)}

/-- It suffices to bound the length of one successful certificate per member.
This allows exponentially many sample checks paid for by explicit padding. -/
def ShortProofs (P : List Bool × List Bool → Prop) (t : ℕ → ℕ) : Prop :=
  ∃ a : ℕ, ∀ z ∈ recognized P, ∃ h, fitsLength t z.length h ∧
    ∃ w : List Bool, w.length ≤ 2 ^ (h ^ a) ∧ P (z,w)

theorem verifier_of_certificates {P : List Bool × List Bool → Prop} {t : ℕ → ℕ}
    (dec : PDec enc P) (short : ShortProofs P t) : UniformVerifier t (recognized P) := by
  obtain ⟨a,small⟩ := short
  obtain ⟨V,d,run⟩ := Delay.raw_check dec
  refine ⟨V,a,d+1,?_,?_⟩
  · exact fun z w s hs => ⟨w,(run z w).2 s hs⟩
  intro z hz
  obtain ⟨h,fits,w,hw,ok⟩ := small z hz
  let B := z.length + 2 ^ (h ^ a) + 2
  have pos : 0 < B := by unfold B; omega
  have le : z.length + w.length + 2 ≤ B := by unfold B; omega
  refine ⟨h,fits,w,?_,Delay.outputs_mono ((run z w).1 ok) ?_⟩
  · exact (show w.length ≤ B by unfold B; omega).trans (Nat.le_self_pow (Nat.succ_ne_zero d) B)
  · exact (Nat.pow_le_pow_left le d).trans (Nat.pow_le_pow_right pos (Nat.le_succ _))

end Jet
