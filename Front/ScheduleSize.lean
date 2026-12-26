import Front.Schedule
import Front.NodeCost

namespace Front

variable {I X J : Type} {U : J → Finset X} {d a l : ℕ}

theorem Routing.selCount (r : Routing I X J d a l) :
    Fintype.card ↥r.sels = 2 ^ prefixWidth a := by
  rw [Fintype.card_congr r.labels, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- All child outputs for all groups together occupy five parent tables. -/
theorem Routing.output_count (r : Routing I X J d a l) :
    Fintype.card (GroupIndex d a) *
      (Fintype.card (Finset (Slots a)) * Fintype.card (Routing.ChildPoints d l) +
       Fintype.card (Finset (Slots a)) * Fintype.card (Routing.ChildPoints d l) +
       Fintype.card ↥r.sels * Fintype.card (Routing.ChildPoints d l)) =
      5 * Nat.card (Points I X) := by
  rw [← Nat.card_congr r.assemble, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, mask_count, r.selCount]
  ring

namespace Schedule

/-- Number of different paths of branch kinds at the leaf level. -/
def paths {d : ℕ} {I X J : Type} {U : J → Finset X}
    (tree : Schedule d I X J U) : ℕ :=
  match tree with
  | .leaf .. => 1
  | .fork _ left right diag => left.paths + right.paths + diag.paths

theorem paths_eq (tree : Schedule d I X J U) : tree.paths = 3 ^ d := by
  induction tree with
  | leaf => rfl
  | fork r left right diag hl hr hd =>
    rw [paths, hl, hr, hd, pow_succ]
    omega

/-- Count the table entries at each distance from the root. Each outer
group makes two calls per mask and one correction call per selector. -/
noncomputable def entries {d : ℕ} {I X J : Type} {U : J → Finset X}
    (tree : Schedule d I X J U) (level : ℕ) : ℕ :=
  match level, tree with
  | 0, _ => Nat.card (Points I X)
  | _+1, .leaf .. => 0
  | k+1, .fork (d := t) (a := b) r left right diag =>
    Fintype.card (GroupIndex t b) *
      (Fintype.card (Finset (Slots b)) * left.entries k +
       Fintype.card (Finset (Slots b)) * right.entries k +
       Fintype.card ↥r.sels * diag.entries k)

theorem entries_eq (tree : Schedule d I X J U) (level : ℕ) (within : level ≤ d) :
    tree.entries level = 5 ^ level * Nat.card (Points I X) := by
  induction tree generalizing level with
  | leaf =>
    have : level = 0 := by omega
    subst level
    rw [entries, pow_zero, one_mul]
  | @fork I X J U d a l r left right diag hl hr hd =>
    cases level with
    | zero => rw [entries, pow_zero, one_mul]
    | succ k =>
      have h := Nat.le_of_succ_le_succ within
      rw [entries, hl k h, hr k h, hd k h, pow_succ, mul_assoc (5 ^ k), ← r.output_count]
      simp only [Nat.card_eq_fintype_card]
      ring

/-- Number of initial term values on visible subsets at all leaves. -/
def inputs {d : ℕ} {I X J : Type} {U : J → Finset X}
    (tree : Schedule d I X J U) [Fintype X] [DecidableEq X] [Fintype J] : ℕ :=
  match tree with
  | .leaf .. => ∑ j, (Finset.univ \ U j).powerset.card
  | .fork (d := t) (a := b) r left right diag =>
    Fintype.card (GroupIndex t b) *
      (Fintype.card (Finset (Slots b)) * left.inputs +
       Fintype.card (Finset (Slots b)) * right.inputs +
       Fintype.card ↥r.sels * diag.inputs)

theorem inputs_le (tree : Schedule d I X J U) [fi : Fintype I] [fx : Fintype X] [dx : DecidableEq X]
    [fj : Fintype J] : tree.inputs ≤ tree.entries d := by
  revert fi fx dx fj
  induction tree with
  | @leaf I X J U i unique l once cover a terms room =>
    intro _ _ _ _
    classical
    rw [inputs, entries, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fun, ZMod.card, Fintype.card_eq_one_iff.mpr ⟨i,unique⟩, pow_one]
    rw [Nat.card_eq_fintype_card] at terms
    exact leaf_volume terms U room
  | fork r left right diag hl hr hd =>
    intro _ _ _ _
    rw [inputs, entries]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hr)) (Nat.mul_le_mul_left _ hd))

end Schedule
end Front
