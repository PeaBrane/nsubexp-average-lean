import Front.ProductSum

namespace Front
open SumsOfProducts Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

abbrev ProductInput := (ℕ × ℕ) × List SignedBit
def encHeader := encProd encUnary encUnary
def encProducts := encProd encHeader (encList encPairBit)
def prodWidth (v : ProductInput) := (encHeader v.1).length + Nat.size v.2.length
def prodVolume (v : ProductInput) := v.2.length + 2 ^ shaved v.1.1
def productHeader (m : Metadata) := (m.1.1, rowCount m)
def productModulus (p rows : ℕ) := 2 ^ (p + rows + 4 * blockCount p ^ 2 + 4)

def ProductTime (f : ProductInput → Bool) := Fast prodWidth prodVolume encProducts encBool f

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem productHeader_time : ComputableInPolyTime productHeader encMeta encHeader := by
  have p : ComputableInPolyTime (fun m : Metadata => m.1.1) encMeta encUnary :=
    (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) Boolean.encCode)
  exact p.prod rowCount_time

theorem productModulus_eq {p : ℕ} (C : Circuit Boolean.signature p 1) :
    productModulus p (p + C.size + 1) = modulus C (blockCount p) := by
  unfold productModulus modulus
  congr 1
  omega

variable {pre : Preprocessor} {f : ProductInput → Bool} {builder : TemplateBuilder}

theorem product_pipeline (poly : ComputableInPolyTime pre encSetup encPlan)
    (reduce : ProductTime f) :
    TableTime (fun v => f (productHeader v.1, productReplies v (generateSlots (guarded pre) v))) := by
  have batch := (prepared_products poly).1
  have count := table_list_bound batch
  obtain ⟨head, small⟩ := meta_fast.poly meta_narrow productHeader_time
  have vol : Bounded tableWidth tableVolume (fun v => 2 ^ shaved v.1.1.1) := by
    refine ⟨0, fun v => ?_⟩
    simp only [tableVolume, pow_zero, mul_one]
    omega
  exact (head.prod batch).then_fast reduce (small.add count.table_size) (count.add vol)

/-- One independent copy of the same reconstruction for each row and
fixing. There is a single signed value per network input. -/
def ProductAgreement (builder : TemplateBuilder) (f : ProductInput → Bool) : Prop :=
  ∀ {p : ℕ} (h : Fits p), ∃ (tree : CoreSchedule p) (n : ℕ) (keys : tree.network.Key ≃ Fin n),
    builder (p, List.range (2 ^ coreBits p)) = rowTemplate h keys ∧
    ∀ (rows : ℕ) (ys : List SignedBit), ys.length = rows * n * 2 ^ freeBits p →
      (f ((p,rows),ys) = true ↔ productTotal keys rows (productModulus p rows) ys = 0)

theorem transfer_of_products (poly : ComputableInPolyTime builder encWidthSetup encTemplate)
    (reduce : ProductTime f) (correct : ProductAgreement builder f) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply transfer_of_tables (product_pipeline (prepare_time poly) reduce)
  intro p h C off w
  obtain ⟨tree, n, keys, gen, check⟩ := correct h
  have reads : generateSlots (guarded (prepare builder)) (tableInput C off w) =
      (rowLayout keys C).stream h := by
    change expandPlan p (guardPlan ((p,off),C.code)
      (rowPlan ((p,off),C.code) (builder (p,List.range (2 ^ coreBits p))))) = _
    rw [gen, rowPlan_eq, guardPlan_eq, expand_plan]
    rfl
  have head : productHeader (tableInput C off w).1 = (p,p+C.size+1) := by
    have len : C.code.1.length = C.size := Program.length_code C.program
    simp only [productHeader, tableInput, rowCount, len]
  dsimp only
  rw [reads, head]
  have size := productReplies_length (tableInput C off w) ((rowLayout keys C).stream h)
  change _ = productCount p _ at size
  rw [packed_count] at size
  rw [check _ _ size, productModulus_eq, productTotal_eq]

end Front
