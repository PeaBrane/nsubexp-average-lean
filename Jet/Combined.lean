import Jet.BranchTypes
import Jet.Guard
import Jet.Framing

/-! The verifier chooses a branch from the length and checks its encoded witness. -/
namespace Jet.Chain
open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.DepthPreservingBFNW.Internal

variable {W : Tester} {r : List Bool → PrenexCNF} {c N K : ℕ}
  (E : EvenChecker W r c K) (O : OddChecker W c K)

def combined (E : EvenChecker W r c K) (O : OddChecker W c K) : Input → Bool
  | (word,h,t,p,z,m,T,As) =>
    let q := addressAt r ((sampleBits h t,p),z)
    header K h t p &&
      ((evenGuard h t word.length && E.run (h,t,p,word,T,As)) ||
        (oddGuard c h t word.length z m (stages q).length &&
          O.run (h,t,p,q,m,word,As.getD 0 ([],[]))))

theorem combined_time (hr : ComputableInPolyTime r encBits encPrenexCNF) :
    ComputableInPolyTime (combined E O) encInput encBool := by
  have a : ComputableInPolyTime id encInput encInput := id'
  have word := a.fst'
  have n := length_bits_comp word
  have h := a.snd'.fst'
  have t := a.snd'.snd'.fst'
  have data := a.snd'.snd'.snd'
  have p := data.fst'
  have z := data.snd'.fst'
  have m := data.snd'.snd'.fst'
  have rest := data.snd'.snd'.snd'
  have entry := listGetDWithInput rest.snd' (const 0) ([],[])
  have q := (addressAt_time hr).comp (((poly_sampleBits h t).prod p).prod z)
  have len : ComputableInPolyTime (fun i : Input =>
      (stages (addressAt r ((sampleBits i.2.1 i.2.2.1, i.2.2.2.1), i.2.2.2.2.1))).length)
      encInput encUnary := by
    simpa only [Function.comp_def, id_eq, instructions, List.length_map] using
      length_list' (instructions_time.comp q)
  have yes := E.poly.comp (h.prod (t.prod (p.prod (word.prod rest))))
  have no := O.poly.comp (h.prod (t.prod (p.prod (q.prod (m.prod (word.prod entry))))))
  exact bool_and' (poly_header K h t p)
    (bool_or' (bool_and' (poly_evenGuard h t n) yes)
      (bool_and' (poly_oddGuard c h t n z m len) no))

theorem combined_iff {word : List Bool} {h t p m : ℕ} {z T : List Bool}
    {As : List Evidence} :
    combined E O (word,h,t,p,z,m,T,As) = true ↔
    (K ≤ h ∧ K ≤ t ∧ 2^(h^60) ≤ p) ∧
    let q := addressAt r ((sampleBits h t,p),z)
    (((h < 2^baseBits h t ∧ word.length = evenLength (baseBits h t) h) ∧
      E.run (h,t,p,word,T,As) = true) ∨
    ((z.length = 3*(sampleBits h t+1) ∧ m < (stages q).length ∧
      oddTag h (addr z) m < 2^codeBits c (sampleBits h t) ∧
      word.length = oddLength (codeBits c (sampleBits h t)) h (addr z) m) ∧
      O.run (h,t,p,q,m,word,As.getD 0 ([],[])) = true)) := by
  simp only [combined, Bool.and_eq_true, Bool.or_eq_true, header_iff, evenGuard_iff, oddGuard_iff]

/-- Common hypotheses at a reachable schedule index. -/
structure Ready (W : Tester) (r : List Bool → PrenexCNF) (c K h t : ℕ) : Prop where
  large : 100 ≤ h
  pos : 1 ≤ t
  cap : t ≤ Nat.log 2 (Nat.log 2 h)
  hc : 0 < c
  big : 100 * (c+1) + 2 ≤ K
  room : ∀ p ≥ 2^(h^60), Room W c h t p
  len : ∀ z : List Bool, z.length = 3*(sampleBits h t+1) →
    (stages (r (paddedAddress (sampleBits h t) z))).length ≤ 2^(c*sampleBits h t)

theorem ready {h t : ℕ} (red : Reduces r c N) (hN : N ≤ K) (hk : spread W c ≤ K)
    (room : ∀ p ≥ 2^(h^60), Room W c h t p) (hh : K ≤ h) (ht : K ≤ t)
    (cap : t ≤ Nat.log 2 (Nat.log 2 h)) : Ready W r c K h t := by
  unfold spread at hk
  refine ⟨by omega, by omega, cap, red.1, by omega, room, ?_⟩
  have pos : 1 ≤ baseBits h t :=
    Nat.mul_pos (Nat.mul_pos (by decide) (show 0 < t by omega)) (Nat.succ_pos _)
  have hb : N ≤ sampleBits h t := (hN.trans ht).trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨_,ok⟩ := red.2.2.2 _ hb
  exact fun z hz => ((ok 1).2.2 z hz).1

end Jet.Chain
