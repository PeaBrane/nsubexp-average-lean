import Front.CompilerTransfer
import Front.TreeRows
import Front.TreePoly

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM SumsOfProducts

/-- The template and arithmetic circuit must use the same network and key order. -/
def CompilesAt {p : ℕ} (h : Fits p) (pair : List Instruction × RowCode) : Prop :=
  ∃ (tree : CoreSchedule p) (n : ℕ) (keys : tree.network.Key ≃ Fin n)
      (out : CoreWords p ≃ Fin (2 ^ coreBits p)),
    pair.1 = rowTemplate h keys ∧
    tree.network.BoundedRows (coreBits p) (Nat.log 2 p / 64) pair.2 keys out

theorem compilesAt_exists {p : ℕ} (h : Fits p) : ∃ pair, CompilesAt h pair := by
  obtain ⟨tree⟩ := coreSchedule_exists h
  have size : Nat.card (CoreWords p) = 2 ^ coreBits p := by
    rw [Nat.card_eq_fintype_card, core_card]
  have rows := tree.hasRows size.le
  unfold Network.HasRows at rows
  rw [show Nat.card (Points (Fin (blockCount p)) (Fin (coreLen p))) = _ from size] at rows
  obtain ⟨cs,n,i,x,ok⟩ := rows
  exact ⟨(rowTemplate h i,cs),tree,n,i,x,rfl,ok⟩

def Compiles (compile : RowCompiler) : Prop :=
  ∀ {p : ℕ} (h : Fits p), CompilesAt h (compile (p,List.range (2 ^ coreBits p)))

theorem Compiles.spec {compile : RowCompiler} (ok : Compiles compile) : CompilerSpec compile := by
  obtain ⟨C,cost⟩ := core_rows_poly
  refine ⟨C, ?_⟩
  intro p h
  obtain ⟨tree,n,i,x,template,depth,width,eval⟩ := ok h
  have bound := Nat.mul_le_mul_right (2 ^ coreBits p) (cost h).1
  rw [Nat.mul_comm ((p+2)^C)] at bound
  exact ⟨depth.trans (cost h).2, width.2.2.mono bound, tree,n,i,x,template,eval⟩

/-- Finite existence alone. The choices in this proof give no time bound. -/
theorem compilerSpec_exists : ∃ compile, CompilerSpec compile := by
  classical
  let compile : RowCompiler := fun z =>
    if h : Fits z.1 then Classical.choose (compilesAt_exists h) else ([],[])
  refine ⟨compile, Compiles.spec ?_⟩
  intro p h
  simp only [compile, dite_eq_left h]
  exact Classical.choose_spec (compilesAt_exists h)

theorem transfer_of_compiles {compile : RowCompiler}
    (poly : ComputableInPolyTime compile encWidthSetup encCompilation)
    (ok : Compiles compile) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 :=
  transfer_of_compiler poly ok.spec

end Front
