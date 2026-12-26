import Front.SmallCore
import Front.TableAccess

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM Filter

def coreCount (m : Metadata) := 2 ^ coreBits m.1.1

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem coreCount_time : ComputableInPolyTime coreCount encMeta encNat := by
  have get : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have k := block_time.comp get
  exact binary_two_pow.comp (unary_mul' k
    (unary_mul' (unary_mul' (const (2^16)) ((unary_pow 11).comp k))
      (unary_mul' (const 6) ((unary_pow 2).comp k))))

variable {X : Type} {n len : X → ℕ} {m : X → Metadata} {e : X ↪ List Bool}

theorem coreCount_bound (vol : Bounded n len (fun x => 2 ^ shaved (m x).1.1)) (d : ℕ) :
    Bounded n len (fun x => coreCount (m x) ^ d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (core_power d)
  let F := fun p => (2 ^ coreBits p : ℕ) ^ d
  let c := (Finset.range N).sup F
  refine (vol.add ((Narrow.const n c).bounded len)).mono fun x => ?_
  let p := (m x).1.1
  change F p ≤ 2 ^ shaved p + c
  by_cases big : N ≤ p
  · exact (hN p big).trans (Nat.le_add_right _ _)
  · have le : F p ≤ c := Finset.le_sup (f := F) (Finset.mem_range.mpr (by omega))
    exact le.trans (Nat.le_add_left _ _)

def coreSetup (m : Metadata) := (m, List.range (coreCount m))
def encSetup := encProd encMeta (encList encNat)

theorem coreSetup_fast (hm : Fast n len e encMeta m)
    (width : Narrow n (fun x => (encMeta (m x)).length))
    (vol : Bounded n len (fun x => 2 ^ shaved (m x).1.1)) :
    Fast n len e encSetup (fun x => coreSetup (m x)) := by
  obtain ⟨run, bits⟩ := hm.poly width coreCount_time
  have count := coreCount_bound vol 1
  simp only [pow_one] at count
  exact hm.prod (run.range count bits)

theorem coreSetup_width (hm : Fast n len e encMeta m)
    (width : Narrow n (fun x => (encMeta (m x)).length)) :
    ∃ w : X → ℕ, Narrow n w ∧ ∀ x,
      (encSetup (coreSetup (m x))).length + 1 ≤ coreCount (m x) * w x := by
  have bits := (hm.poly width coreCount_time).2
  have head := ((Narrow.two n).mul width).add (Narrow.two n)
  have item := ((Narrow.two n).mul bits).add (Narrow.one n)
  refine ⟨_, head.add item, fun x => ?_⟩
  dsimp only [coreSetup, encSetup]
  rw [Cslib.Encoding.length_encProd, Nat.mul_add]
  have h := length_encList_le encNat (List.range (coreCount (m x)))
    (b := (encNat (coreCount (m x))).length)
    (fun i hi => length_encNat_mono (List.mem_range.mp hi).le)
  rw [List.length_range] at h
  have pos : 1 ≤ coreCount (m x) := Nat.one_le_two_pow
  have head_le := Nat.mul_le_mul_right (2 * (encMeta (m x)).length + 2) pos
  rw [one_mul] at head_le
  dsimp only
  omega

/-- Work polynomial in the metadata and in the size of one short table
is allowed once per input. The machine constructs its own index list. -/
theorem core_preprocess {A : Type} {a : A ↪ List Bool} {f : Metadata × List ℕ → A}
    (hm : Fast n len e encMeta m)
    (width : Narrow n (fun x => (encMeta (m x)).length))
    (vol : Bounded n len (fun x => 2 ^ shaved (m x).1.1))
    (poly : ComputableInPolyTime f encSetup a) :
    Fast n len e a (fun x => f (coreSetup (m x))) := by
  obtain ⟨_, _, hT, _, run⟩ := poly.exists_computableInO
  obtain ⟨c,d,hcd⟩ := hT.exists_le
  obtain ⟨w,hw,b⟩ := coreSetup_width hm width
  refine (coreSetup_fast hm width vol).after run ?_
  refine (((coreCount_bound vol d).mul (hw.pow d)).mul (Narrow.const n c)).mono fun x => ?_
  refine (hcd (coreSetup (m x))).trans ?_
  rw [mul_comm _ c, ← mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (b x) d)

end Front
