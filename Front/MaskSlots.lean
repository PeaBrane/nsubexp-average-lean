import Front.Stride

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM

def maskSlot (p j : ℕ) (s : FactorSlot) (y : SignedBit) : SignedBit :=
  if 0 < s.2.2.2.length then y
  else (decide (0 < (j >>> freeBits p) % blockCount p),false)

def maskedAt (v : TableInput) (ss : List FactorSlot) (j : ℕ) : SignedBit :=
  let s := ss.getD j Layout.pad
  maskSlot v.1.1.1 j s (evaluateSlot v s)

def maskedValues (v : TableInput) (ss : List FactorSlot) : List SignedBit :=
  (List.range ss.length).map (maskedAt v ss)

theorem maskedValues_length (v : TableInput) (ss : List FactorSlot) :
    (maskedValues v ss).length = ss.length := by simp [maskedValues]

theorem maskedValues_get (v : TableInput) (ss : List FactorSlot) {j : ℕ} (hj : j < ss.length) :
    (maskedValues v ss).getD j (false,false) = maskedAt v ss j := by
  have valid : j < (List.range ss.length).length := by simpa using hj
  rw [maskedValues, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem valid, List.getElem_range]
  rfl

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem maskSlot_time :
    ComputableInPolyTime
      (fun z : Metadata × ℕ × FactorSlot × SignedBit =>
        maskSlot z.1.1.1 z.2.1 z.2.2.1 z.2.2.2)
      (encProd encMeta (encProd encNat (encProd encSlot encPairBit))) encPairBit := by
  let inner := encProd encNat (encProd encSlot encPairBit)
  have m := fst encMeta inner
  have x := snd encMeta inner
  have high := recipe_index_time.comp (m.prod x.fst')
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have depth := (unary_div_const 64).comp (unary_log_two.comp (p.comp m))
  have slot := binary_mod_two_pow high depth
  have s := x.snd'.fst'
  unfold encSlot at s
  have actual := unary_lt' (const 0) (length_bits.comp s.snd'.snd'.snd')
  have pad := (binary_lt' (const 0) slot).prod (const (encOut := encBool) false)
  have result := ComputableInPolyTime.ite actual x.snd'.snd' pad
  simp only [Function.comp_def, decide_eq_true_eq] at result
  exact result

variable {slots : TableInput → List FactorSlot}

theorem mask_batch (ss : Batch encSlot slots)
    (ix : Batch encNat (fun v => List.range (slots v).length)) :
    Batch encPairBit (fun v => maskedValues v (slots v)) := by
  have sel := ss.pick ix Layout.pad
  have ev := evaluateSlot_time sel
  simp only [List.map_map, Function.comp_def] at ev
  have both := Batch.pair sel ev
  have ids : Batch encNat (fun v => (List.range (slots v).length).map id) := by
    simpa only [List.map_id] using ix
  have all := Batch.pair ids both
  have run := all.withMeta maskSlot_time
  simp only [List.map_map, Function.comp_def, id_eq] at run
  exact run

theorem index_batch (ys : Batch encPairBit (fun v => maskedValues v (slots v)))
    (ix : Batch encNat (fun v => List.range (slots v).length)) :
    Batch encCell (fun v => indexCells (maskedValues v (slots v))) := by
  have val := ys.pick ix (false,false)
  have ids : Batch encNat (fun v => (List.range (slots v).length).map id) := by
    simpa only [List.map_id] using ix
  simp only [indexCells, maskedValues_length]
  exact Batch.pair ids val

end Front
