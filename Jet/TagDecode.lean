import Jet.Tagged

/-! # Identifying the unique verifier branch at a coded length -/

namespace Jet.Chain

open Cslib Cslib.Complexity

private theorem even_ne_odd {B h B' h' z m : ℕ} :
    evenLength B h ≠ oddLength B' h' z m := by
  intro eq
  have he := congrArg (fun n : ℕ ↦ n % 2) eq
  exact Nat.zero_ne_one (by simpa only [evenLength_mod, oddLength_mod] using he)

theorem mem_even {W : Tester} {r : List Bool → PrenexCNF} {c K h : ℕ} {t : ℕ → ℕ}
    {word : List Bool} (hh : K ≤ h) (ht : K ≤ t h) (small : h < 2 ^ baseBits h (t h))
    (len : word.length = evenLength (baseBits h (t h)) h) :
    word ∈ tagged W r c K t ↔ evenWord W r c K h (t h) word := by
  constructor
  · rintro ⟨i, _, _, branch⟩
    rcases branch with ⟨hi, eq, ok⟩ | ⟨z, _, m, _, _, eq, _⟩
    · have he := ((evenLength_inj hi small).mp (eq.symm.trans len)).2
      subst i
      exact ok
    · exact (even_ne_odd (len.symm.trans eq)).elim
  · exact fun ok ↦ ⟨h, hh, ht, Or.inl ⟨small, len, ok⟩⟩

theorem mem_odd {W : Tester} {r : List Bool → PrenexCNF} {c K h : ℕ} {t : ℕ → ℕ}
    {word z : List Bool} {m : ℕ} (hh : K ≤ h) (ht : K ≤ t h)
    (hz : z.length = 3 * (sampleBits h (t h) + 1))
    (hm : m < (stages (r (paddedAddress (sampleBits h (t h)) z))).length)
    (small : oddTag h (addr z) m < 2 ^ codeBits c (sampleBits h (t h)))
    (len : word.length = oddLength (codeBits c (sampleBits h (t h))) h (addr z) m) :
    word ∈ tagged W r c K t ↔
      oddWord W c K h (t h) (r (paddedAddress (sampleBits h (t h)) z)) m word := by
  constructor
  · rintro ⟨i, _, _, branch⟩
    rcases branch with ⟨_, eq, _⟩ | ⟨y, hy, j, _, hi, eq, ok⟩
    · exact (even_ne_odd (eq.symm.trans len)).elim
    · obtain ⟨_, hi', ha, hj⟩ := (oddLength_inj hi small).mp (eq.symm.trans len)
      subst i
      have he := addr_inj (hy.trans hz.symm) ha
      subst y
      subst j
      exact ok
  · exact fun ok ↦ ⟨h, hh, ht, Or.inr ⟨z, hz, m, hm, small, len, ok⟩⟩

end Jet.Chain
