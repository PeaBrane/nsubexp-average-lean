import Front.ProductTransfer

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev FromProducts {B : Type} (b : B ↪ List Bool) (g : ProductInput → B) :=
  Fast prodWidth prodVolume encProducts b g

theorem header_narrow : Narrow prodWidth (fun v => (encHeader v.1).length) := by
  refine ⟨1, fun v => ?_⟩
  simp only [prodWidth, pow_one]
  omega

theorem products_input_bound : Bounded prodWidth prodVolume (fun v => (encProducts v).length) := by
  have vol : Bounded prodWidth prodVolume (fun v => v.2.length) := by
    refine ⟨0, fun v => ?_⟩
    simp only [prodVolume, pow_zero, mul_one]
    exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have head := ((Narrow.two prodWidth).mul header_narrow).add (Narrow.one prodWidth)
  refine ((head.bounded prodVolume).add (vol.mul (Narrow.const _ 9))).mono fun v => ?_
  rw [encProducts, Cslib.Encoding.length_encProd]
  exact Nat.add_le_add le_rfl (length_encList_le encPairBit v.2 (b := 4)
    (fun y _ => (signed_width y).le))

theorem header_fast : FromProducts encHeader Prod.fst :=
  ⟨_, _, (ComputableInDegree.fst encHeader (encList encPairBit)).inO_one, products_input_bound⟩

theorem products_fast : FromProducts (encList encPairBit) Prod.snd :=
  ⟨_, _, (ComputableInDegree.snd encHeader (encList encPairBit)).inO_one, products_input_bound⟩

def setupProducts (h : ℕ × ℕ) := (h, List.range (2 ^ coreBits h.1))
def encProductSetup := encProd encHeader (encList encNat)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem product_setup {A : Type} {a : A ↪ List Bool} {f : (ℕ × ℕ) × List ℕ → A}
    (poly : ComputableInPolyTime f encProductSetup a) :
    FromProducts a (fun v => f (setupProducts v.1)) := by
  have extend : ComputableInPolyTime (fun h : ℕ × ℕ => ((h, ([],[])) : Metadata)) encHeader encMeta :=
    (show ComputableInPolyTime id encHeader encHeader from id').prod (const (encOut := Circuits.Boolean.encCode) ([],[]))
  obtain ⟨run,small⟩ := header_fast.poly header_narrow extend
  have vol : Bounded prodWidth prodVolume (fun v => 2 ^ shaved v.1.1) := by
    refine ⟨0, fun v => ?_⟩
    simp only [prodVolume, pow_zero, mul_one]
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  have forget : ComputableInPolyTime (fun t : Metadata × List ℕ => (t.1.1,t.2))
      encSetup encProductSetup := (fst encMeta (encList encNat)).fst'.prod (snd encMeta (encList encNat))
  exact core_preprocess run small vol (poly.comp forget)

end Front
