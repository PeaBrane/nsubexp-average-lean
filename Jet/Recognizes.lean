import Jet.Combined
import Jet.Qualitative

/-! Correctness holds on every word. The padding bound in the completeness
direction only charges for one successful proof. -/
namespace Jet.Chain
open Cslib Cslib.Complexity
open Cslib.Complexity.DepthPreservingBFNW.Internal

variable {W : Tester} {r : List Bool → PrenexCNF} {c K : ℕ}
  (E : EvenChecker W r c K) (O : OddChecker W c K)
  {t : ℕ → ℕ}

private theorem Ready.even {h t n : ℕ} (good : Ready W r c K h t)
    (eq : n = evenLength (baseBits h t) h) :
    bfnwNg (3 * (sampleBits h t + 1)) (2 ^ (sampleBits h t / K)) ≤ n := by
  rw [eq]
  have k := good.big
  exact (even_code good.large good.pos good.cap (show 3 ≤ K by omega)).2.2.2

private theorem Ready.odd {h t n m : ℕ} (good : Ready W r c K h t)
    {z : List Bool} (hz : z.length = 3*(sampleBits h t+1))
    (hm : m < (stages (r (paddedAddress (sampleBits h t) z))).length)
    (eq : n = oddLength (codeBits c (sampleBits h t)) h (addr z) m) :
    oddArity (arity (r (paddedAddress (sampleBits h t) z))) (fieldWidth c (sampleBits h t))
      (2^(c*sampleBits h t)) (depthCap h t / K) ≤ n := by
  rw [eq]
  have key := addr_lt z
  rw [hz] at key
  have size := good.len z hz
  exact (odd_code good.large good.pos good.cap good.hc good.big
    ((arity_le _).trans size) key (hm.le.trans size)).2.2.2

theorem combined_sound (valid : ∀ h ≥ K, K ≤ t h → Ready W r c K h (t h))
    (word : List Bool) (h : ℕ) (a : ProofData)
    (run : combined E O (word,h,t h,a) = true) : word ∈ tagged W r c K t := by
  obtain ⟨p,z,m,T,As⟩ := a
  obtain ⟨⟨hh,ht,hp⟩,cases⟩ := (combined_iff E O).mp run
  have good := valid h hh ht
  have room := good.room p hp
  refine ⟨h,hh,ht,?_⟩
  rcases cases with ⟨⟨small,eq⟩,ok⟩ | ⟨⟨hz,hm,small,eq⟩,ok⟩
  · exact .inl ⟨small,eq,(E.spec word room good.len (good.even eq)).1 T As ok⟩
  · rw [addressAt_eq r room.addresses hz] at hm ok
    refine .inr ⟨z,hz,m,hm,small,eq,?_⟩
    exact (O.spec word room (good.len z hz) hm.le (good.odd hz hm eq)).1 _ ok

theorem combined_complete (valid : ∀ h ≥ K, K ≤ t h → Ready W r c K h (t h))
    (word : List Bool) (mem : word ∈ tagged W r c K t) :
    ∃ h, 100 ≤ h ∧ fitsLength t word.length h ∧
      ∃ a, (encProofData a).length ≤ 2^(h^61) ∧ combined E O (word,h,t h,a) = true := by
  obtain ⟨h,hh,ht,cases⟩ := mem
  have good := valid h hh ht
  let p := 2^(h^60)
  have room := good.room p le_rfl
  refine ⟨h,good.large,?_⟩
  rcases cases with ⟨small,eq,ok⟩ | ⟨z,hz,m,hm,small,eq,ok⟩
  · obtain ⟨T,As,run,hT,ha,he⟩ := (E.spec word room good.len (good.even eq)).2 ok
    refine ⟨(pow_le_evenLength _ _).trans_eq eq.symm,(p,[],0,T,As),?_,?_⟩
    · exact proofData_small good.large (Nat.zero_le _) (Nat.zero_le _) hT ha he
    · exact (combined_iff E O).mpr ⟨⟨hh,ht,le_rfl⟩,.inl ⟨⟨small,eq⟩,run⟩⟩
  · obtain ⟨A,run,he⟩ := (O.spec word room (good.len z hz) hm.le (good.odd hz hm eq)).2 ok
    have hz' : z.length ≤ p := Nat.lt_two_pow_self.le.trans (by rw [hz]; exact room.addresses)
    have hm' : m ≤ p := hm.le.trans ((good.len z hz).trans room.stages)
    refine ⟨fits_odd good.pos eq,(p,z,m,[],[A]),?_,?_⟩
    · exact proofData_small good.large hz' hm' (Nat.zero_le _) (Nat.two_pow_pos _)
        (by simpa using he)
    · apply (combined_iff E O).mpr
      refine ⟨⟨hh,ht,le_rfl⟩, .inr ?_⟩
      rw [addressAt_eq r room.addresses hz]
      exact ⟨⟨hz,hm,small,eq⟩,run⟩

end Jet.Chain
