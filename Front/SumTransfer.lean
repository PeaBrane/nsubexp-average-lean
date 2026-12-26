import Front.OutputOrder
import Front.SumTest

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM SumsOfProducts

abbrev Reconstruction := ProductInput → List ℕ

/-- The output index, like the input key, is followed by the fixing in
the least significant bits. Only correctness of each individual value
is required of the remaining arithmetic computation. -/
def Restores (builder : TemplateBuilder) (g : Reconstruction) : Prop :=
  ∀ {p : ℕ} (h : Fits p), ∃ (tree : CoreSchedule p) (n : ℕ)
      (keys : tree.network.Key ≃ Fin n) (out : CoreWords p ≃ Fin (2 ^ coreBits p)),
    builder (p, List.range (2 ^ coreBits p)) = rowTemplate h keys ∧
    ∀ (rows : ℕ) (ys : List SignedBit), ys.length = rows * n * 2 ^ freeBits p →
      ∀ (r : Fin rows) (u : Fin (2 ^ freeBits p)) (x : CoreWords p),
        ((g ((p,rows),ys)).getD (productIndex p (2 ^ coreBits p) r.val (out x).val u.val)
          0 : ZMod (productModulus p rows)) =
        tree.network.restore (fun k =>
          (signedInt (ys.getD (productIndex p n r.val (keys k).val u.val) (false,false)) :
            ZMod (productModulus p rows))) x

theorem Restores.agrees {builder : TemplateBuilder} {g : Reconstruction}
    (correct : Restores builder g) : ProductAgreement builder (sumTest g) := by
  intro p h
  obtain ⟨tree,n,keys,out,gen,check⟩ := correct h
  refine ⟨tree,n,keys,gen,?_⟩
  intro rows ys size
  rw [sumTest_eq]
  change (∑ i : Fin (sumCount (p,rows)),
    ((g ((p,rows),ys)).getD i.val 0 : ZMod (productModulus p rows))) = 0 ↔ _
  rw [output_sum h out rows (fun i => ((g ((p,rows),ys)).getD i 0 : ZMod (productModulus p rows)))]
  have eq := check rows ys size
  simp only [eq, productTotal]

theorem transfer_of_restoration {builder : TemplateBuilder} {g : Reconstruction}
    (poly : ComputableInPolyTime builder encWidthSetup encTemplate)
    (run : ProductBatch encNat g) (correct : Restores builder g) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 :=
  transfer_of_products poly (sumTest_time run) correct.agrees

end Front
