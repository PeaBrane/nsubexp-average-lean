import Front.RecipeEntry
import Front.ProductOrder

namespace Front
open Cslib.Circuits SumsOfProducts

variable {p n : ℕ} {tree : CoreSchedule p} {C : Circuit Boolean.signature p 1}

/-- A common enumeration of the leaf positions determines the order of
rows, positions and padded slots. The outer fixing varies fastest. -/
noncomputable def rowOrder (C : Circuit Boolean.signature p 1) (keys : tree.network.Key ≃ Fin n) :
    PatternPos tree C ≃ Fin ((p + C.size + 1) * (n * blockCount p)) :=
  (productOrder (Equiv.ofBijective _ (rowSerial_bijective C))
    (productOrder keys (Equiv.refl (Fin (blockCount p)))).symm).symm

def insertFixing : PatternPos tree C × Fixing p ≃ SlotAddress tree C where
  toFun a := (a.1.1,a.2,a.1.2)
  invFun a := ((a.1,a.2.2),a.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (ord : PatternPos tree C ≃ Fin n) (h : Fits p)

def orderedLayout : Layout tree C :=
  ⟨n * 2 ^ freeBits p, (productOrder ord (freeNumber p)).trans insertFixing⟩

def recipes (ord : PatternPos tree C ≃ Fin n) (h : Fits p) : List Recipe :=
  List.ofFn fun i => recipeEntry h C tree (ord.symm i)

/-- Counts and positions are binary. Each recipe is a short local record. -/
abbrev Plan := ℕ × List Recipe

def plan (ord : PatternPos tree C ≃ Fin n) (h : Fits p) : Plan :=
  ((orderedLayout ord).count, recipes ord h)

def instantiate (bits : ℕ) (rs : List Recipe) (i : ℕ) : FactorSlot :=
  runRecipe (i % 2^bits, rs.getD (i >>> bits) padRecipe)

def expandPlan (p : ℕ) (a : Plan) : List FactorSlot :=
  (List.range a.1).map (instantiate (freeBits p) a.2)

theorem recipe_lookup (q : PatternPos tree C) :
    (recipes ord h).getD (ord q).val padRecipe = recipeEntry h C tree q := by
  simp [recipes]

theorem expand_plan :
    expandPlan p (plan ord h) = (orderedLayout ord).stream h := by
  unfold expandPlan plan Layout.stream
  apply ofFn_map_range
  intro i
  let q := productOrder ord (freeNumber p) i
  have f : (ord q.1).val = i.val / 2 ^ freeBits p := productOrder_fst _ _ i
  have s : (freeNumber p q.2).val = i.val % 2 ^ freeBits p := productOrder_snd _ _ i
  change instantiate (freeBits p) (recipes ord h) i.val =
    Layout.entry h (tree := tree) (C := C) (q.1.1, q.2, q.1.2)
  rw [instantiate, Nat.shiftRight_eq_div_pow, ← f, ← s, recipe_lookup]
  exact run_recipeEntry h C q.2 tree q.1

theorem plan_exists (tree : CoreSchedule p) (C : Circuit Boolean.signature p 1) :
    ∃ n : ℕ, Nonempty (PatternPos tree C ≃ Fin n) := by
  letI := tree.network.finite
  exact ⟨_, ⟨rowOrder (tree := tree) C (Fintype.equivFin tree.network.Key)⟩⟩

end Front
