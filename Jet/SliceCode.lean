import Jet.TagDecode
import Jet.CodeBounds

/-! The schedule and the input length determine a unique interpretation.
Only the proof chooses an address or suffix after analyzing a table. -/

namespace Jet.Chain
open Cslib Cslib.Complexity

theorem tagged_slices {W : Tester} {r : List Bool → PrenexCNF} {c K h : ℕ} {t : ℕ → ℕ}
    (cap : t h ≤ Nat.log 2 (Nat.log 2 h)) (pos : 0 < c)
    (hk : 100*(c+1)+2 ≤ K) (hh : K ≤ h) (ht : K ≤ t h)
    (len : ∀ z, List.length z = 3 * (sampleBits h (t h) + 1) →
      (stages (r (paddedAddress (sampleBits h (t h)) z))).length ≤ 2^(c * sampleBits h (t h))) :
    let b := sampleBits h (t h)
    Slices (tagged W r c K t) W r h (baseBits h (t h)) b (depthCap h (t h)) K
      (fieldWidth_ne c b) (nodes c b) := by
  have H : 100 ≤ h := by omega
  have T : 1 ≤ t h := by omega
  constructor
  · obtain ⟨tag,long,short,fit⟩ := even_code H T cap (by omega : 3 ≤ K)
    obtain ⟨pad,eq⟩ := Nat.exists_eq_add_of_le fit
    rw [eq] at long short
    refine ⟨pad,long,short,?_⟩
    intro x
    have size := (List.length_ofFn (f := x)).trans eq.symm
    rw [mem_even hh ht tag size]
    exact acceptsPadded_iff
  · intro z hz
    dsimp only
    intro m hm
    have bound := len z hz
    have val := addr_lt z
    rw [hz] at val
    obtain ⟨tag,long,short,fit⟩ := odd_code H T cap pos hk
      ((arity_le _).trans bound) val (hm.le.trans bound)
    obtain ⟨pad,eq⟩ := Nat.exists_eq_add_of_le fit
    rw [eq] at long short
    refine ⟨pad,long,short,?_⟩
    intro x
    have size := (List.length_ofFn (f := x)).trans eq.symm
    rw [mem_odd hh ht hz hm tag size]
    exact acceptsPadded_iff

end Jet.Chain
