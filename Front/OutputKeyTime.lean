import Front.OutputData
import Front.PlanTime

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem extraWidth_time : ComputableInPolyTime extraWidth encUnary encUnary :=
  (unary_pow 2).comp block_time

private theorem keyWidthBits_time : ComputableInPolyTime keyWidthBits encUnary encUnary :=
  unary_add' (const 2) (unary_add' extraWidth_time extraWidth_time)

private theorem fourCode_time : ComputableInPolyTime fourCode encNat (encFin 4) := by
  have j : ComputableInPolyTime (fun n : ℕ => n) encNat encNat := id'
  have test (k : ℕ) := j.decide_eq' (const k)
  have digit (k : Fin 4) : ComputableInPolyTime (fun _ : ℕ => k) encNat (encFin 4) := const k
  have run := ComputableInPolyTime.ite (test 0) (digit 0)
    (ComputableInPolyTime.ite (test 1) (digit 1)
      (ComputableInPolyTime.ite (test 2) (digit 2) (digit 3)))
  simp only [decide_eq_true_eq] at run
  exact run

private theorem outputKey_time :
    ComputableInPolyTime (fun z : ℕ × ℕ => outputKey z.1 z.2)
      (encProd encUnary encNat) encKey := by
  have q := extraWidth_time.comp (fst encUnary encNat)
  have shift := unary_to_binary.comp q
  have j := snd encUnary encNat
  have top := binary_shiftRight' j shift
  have tag := fourCode_time.comp (binary_shiftRight' top shift)
  exact tag.prod ((binary_mod_two_pow top q).prod (binary_mod_two_pow j q))

theorem outputKeys_time :
    ComputableInPolyTime (fun z : ℕ × ℕ => outputKeys z.1 z.2)
      (encProd encUnary encNat) (encProd encKey encKey) := by
  have p := fst encUnary encNat
  have t := snd encUnary encNat
  have w := keyWidthBits_time.comp p
  have top := binary_shiftRight' t (unary_to_binary.comp w)
  exact (outputKey_time.comp (p.prod (binary_mod_two_pow top w))).prod
    (outputKey_time.comp (p.prod (binary_mod_two_pow t w)))

theorem outputBits_time :
    ComputableInPolyTime (fun z : ℕ × ℕ => outputBits z.1 z.2)
      (encProd encUnary encNat) encBits := by
  have p := fst encUnary encNat
  have shift := unary_to_binary.comp (keyWidthBits_time.comp p)
  have x := binary_shiftRight' (binary_shiftRight' (snd encUnary encNat) shift) shift
  have ids := rangeBinary_time.comp (extraWidth_time.comp p)
  have bit := binary_testBit_binary (fst encNat encNat) (snd encNat encNat)
  exact listToBits.comp (ComputableInPolyTime.mapWith bit x ids)

end Front
