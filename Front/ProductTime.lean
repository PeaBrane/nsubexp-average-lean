import Front.MaskSlots
import Front.StrideTime
import Front.ProductIndex

namespace Front
open SumsOfProducts Cslib Cslib.Encoding Turing.MultiTapeTM

def productCount (p m : ℕ) := m >>> (Nat.log 2 p / 64)

def productCells (v : TableInput) (ss : List FactorSlot) :=
  (passStrides v.1).foldl prodStep (indexCells (maskedValues v ss))

def productReplies (v : TableInput) (ss : List FactorSlot) : List SignedBit :=
  (List.range (productCount v.1.1.1 ss.length)).map fun j =>
    ((productCells v ss).getD (firstSlot v.1.1.1 j) noCell).2

theorem productReplies_length (v : TableInput) (ss : List FactorSlot) :
    (productReplies v ss).length = productCount v.1.1.1 ss.length := by simp [productReplies]

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem productCount_time :
    ComputableInPolyTime (fun z : Metadata × ℕ => productCount z.1.1.1 z.2)
      (encProd encMeta encNat) encNat := by
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have depth := (unary_div_const 64).comp (unary_log_two.comp (p.comp (fst encMeta encNat)))
  exact binary_shiftRight' (snd encMeta encNat) (unary_to_binary.comp depth)

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem firstSlot_time :
    ComputableInPolyTime (fun z : Metadata × ℕ => firstSlot z.1.1.1 z.2)
      (encProd encMeta encNat) encNat := by
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Circuits.Boolean.encCode)
  have k := unary_to_binary.comp (block_time.comp (p.comp (fst encMeta encNat)))
  have f := binary_two_pow.comp (freeBits_time.comp (fst encMeta encNat))
  exact binary_add' (binary_mul' (binary_mul' recipe_index_time k) f) fixing_index_time

theorem productReplies_time {slots : TableInput → List FactorSlot}
    (ss : Batch encSlot slots) (length : FromTable encNat (fun v => (slots v).length)) :
    Batch encPairBit (fun v => productReplies v (slots v)) := by
  have bound := table_list_bound ss.1
  have ix := batch_interval length bound
  have cells := batch_products (index_batch (mask_batch ss ix) ix)
  have small : Narrow tableWidth (fun v => (encNat (slots v).length).length) := by
    simpa only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using bound.table_size
  have count := ((meta_fast.prod length).poly (narrow_prod meta_narrow small) productCount_time).1
  have less : Bounded tableWidth tableVolume
      (fun v => productCount v.1.1.1 (slots v).length) := by
    refine bound.mono fun v => ?_
    rw [productCount, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  have query := (batch_interval count less).withMeta firstSlot_time
  have selected := cells.pick query noCell
  have project : ComputableInPolyTime (Prod.snd : SignedCell → SignedBit) encCell encPairBit :=
    ComputableInPolyTime.snd encNat encPairBit
  have result := selected.localMap project
  simp only [List.map_map, Function.comp_def] at result
  exact result

theorem prepared_products {pre : Preprocessor}
    (poly : ComputableInPolyTime pre encSetup encPlan) :
    Batch encPairBit (fun v => productReplies v (generateSlots (guarded pre) v)) := by
  apply productReplies_time (guarded_generate poly)
  have run := guarded_time poly
  unfold encPlan at run
  simp only [generateSlots, expandPlan, List.length_map, List.length_range]
  exact table_setup run.fst'

end Front
