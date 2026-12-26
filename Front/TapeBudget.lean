import Front.WireReader
import Front.CertificateCode

namespace Front.Source
open Cslib Cslib.Circuits SumsOfProducts Filter

/-- The circuit prefix and all the tables fit in one guess. The exponent
is uniform over the proposed witness circuits at every large length. -/
theorem tape_budget (S : Source) (s : Polynomial ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : List Bool, x.length = n →
      ∀ W : Circuit Boolean.signature (S.r x) 1, W.size ≤ s.eval n →
        S.headLen s x + (S.width x + (S.checker x W).size) * cellCount (S.width x) ≤
          certBits n := by
  obtain ⟨d, hd⟩ := S.wire_count s
  have wire : Narrow List.length (fun x : List Bool => (x.length + 2) ^ d) :=
    ⟨d, fun _ => le_rfl⟩
  obtain ⟨e, he⟩ := (S.headLen_narrow s).add wire
  obtain ⟨M, hm⟩ := eventually_atTop.mp cell_saving
  filter_upwards [slice_budget S.c e, eventually_ge_atTop M] with n hn large
  rintro x rfl W small
  let L := 2 ^ (S.width x - blockCount (S.width x) ^ 2)
  have cells : cellCount (S.width x) ≤ L := by
    rw [cellCount_eq]
    exact hm _ (large.trans (S.length_le x))
  have pre : S.headLen s x ≤ L * S.headLen s x :=
    Nat.le_mul_of_pos_left _ (by unfold L; positivity)
  rw [Nat.mul_comm _ (cellCount _)]
  exact (Nat.add_le_add pre (Nat.mul_le_mul cells (hd x W small))).trans
    ((Nat.left_distrib L _ _).symm.le.trans
      ((Nat.mul_le_mul_left L (he x)).trans (hn _ (S.length_le x) le_rfl)))

end Front.Source
