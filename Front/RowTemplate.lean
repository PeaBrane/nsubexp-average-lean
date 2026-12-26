import Front.PlanTime
import Mathlib.Data.List.OfFn

namespace Front
open Cslib Cslib.Circuits SumsOfProducts

abbrev Instruction := Bool × Recipe

/-- False marks padding. A real instruction takes its row from the caller. -/
def stamp (row : ℕ) (a : Instruction) : Recipe :=
  if a.1 then ((row,a.2.1.2),a.2.2) else padRecipe

def replicateRows (rows : ℕ) (ts : List Instruction) : List Recipe :=
  (List.range rows).flatMap fun row => ts.map (stamp row)

variable {p n : ℕ} {tree : CoreSchedule p} (h : Fits p) (keys : tree.network.Key ≃ Fin n)

def instruction (tree : CoreSchedule p) (x : tree.network.Key × Fin (blockCount p)) :
    Instruction :=
  match (patternTable tree x.1).slots[x.2.val]? with
  | none => (false,padRecipe)
  | some s =>
    (true, (0,s.2.1.val), (numberKey s.1.2.1, numberKey s.1.2.2),
      sources h s.2.2, boolsOf s.1.1)

def rowTemplate (keys : tree.network.Key ≃ Fin n) : List Instruction :=
  List.ofFn fun i => instruction h tree (productOrder keys (Equiv.refl _) i)

theorem stamp_instruction (C : Circuit Boolean.signature p 1) (r : RowIndex C)
    (x : tree.network.Key × Fin (blockCount p)) :
    stamp (rowSerial C r).val (instruction h tree x) = recipeEntry h C tree (r,x) := by
  unfold instruction recipeEntry
  dsimp only
  cases (patternTable tree x.1).slots[x.2.val]? <;> rfl

theorem rowTemplate_length : (rowTemplate h keys).length = n * blockCount p :=
  List.length_ofFn

theorem replicateRows_eq (C : Circuit Boolean.signature p 1) :
    replicateRows (p + C.size + 1) (rowTemplate h keys) =
      recipes (rowOrder (tree := tree) C keys) h := by
  let a := Equiv.ofBijective _ (rowSerial_bijective C)
  let b := productOrder keys (Equiv.refl (Fin (blockCount p)))
  unfold replicateRows recipes
  rw [List.flatMap_def, List.ofFn_mul]
  apply congrArg List.flatten
  apply ofFn_map_range
  intro i
  rw [rowTemplate, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have idx : ∀ k : Fin ((p + C.size + 1) * (n * blockCount p)),
      k.val = i.val * (n * blockCount p) + j.val →
      (rowOrder (tree := tree) C keys).symm k = (a.symm i, b j) := by
    intro k hk
    have he : k = finProdFinEquiv (i,j) := by
      apply Fin.ext
      change k.val = j.val + n * blockCount p * i.val
      rw [hk, Nat.mul_comm i.val, Nat.add_comm]
    rw [he]
    change Equiv.prodCongr a.symm b (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [idx _ rfl]
  have e := stamp_instruction h C (a.symm i) (b j)
  change stamp (a (a.symm i)).val _ = _ at e
  rw [Equiv.apply_symm_apply] at e
  exact e

def rowCount (m : Metadata) := m.1.1 + m.2.1.length + 1

def rowPlan (m : Metadata) (ts : List Instruction) : Plan :=
  (rowCount m * ts.length * 2 ^ freeBits m.1.1, replicateRows (rowCount m) ts)

theorem rowPlan_eq (C : Circuit Boolean.signature p 1) (off : ℕ) :
    rowPlan ((p,off),C.code) (rowTemplate h keys) = plan (rowOrder (tree := tree) C keys) h := by
  have len : C.code.1.length = C.size := Program.length_code C.program
  simp only [rowPlan, rowCount, len, rowTemplate_length, replicateRows_eq]
  rfl

end Front
