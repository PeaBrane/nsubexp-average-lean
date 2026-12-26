import Front.LeafTable
import Front.SerialGate
import Front.IndexBits
import Front.ProductOrder

namespace Front
open SumsOfProducts

private theorem subset_ids {m N : ℕ} (big : m ≤ N) :
    (List.range N).filter (fun i ↦ decide (i < m)) = List.range m := by
  induction N, big using Nat.le_induction with
  | base =>
    have keep (ys : List ℕ) (h : ∀ i ∈ ys, i < m) :
        ys.filter (fun i ↦ decide (i < m)) = ys := by
      induction ys with
      | nil => rfl
      | cons i ys ih =>
        have hi := h i (by simp)
        have ht := ih fun j hj ↦ h j (by simp [hj])
        simp [hi, ht]
    exact keep _ fun _ hi ↦ List.mem_range.mp hi
  | succ n hn ih =>
    rw [List.range_succ, List.filter_append, ih]
    simp [Nat.not_lt.mpr hn]

private theorem subset_label_bits {X : Type} [DecidableEq X] (coord : X → ℕ) (xs : List X)
    (s : Finset X) (i : ℕ) (test : ∀ x, i.testBit (coord x) = decide (x ∈ s)) :
    (xs.map coord).filter (fun k ↦ i.testBit k) = labelSet coord xs s := by
  unfold labelSet
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, test x]
    by_cases hx : x ∈ s <;> simp [hx, ih]

/-- The low bits name the coordinates via c. Each label lists them in the supplied order. -/
theorem subsetTable_serial {X : Type} [DecidableEq X] {l : ℕ} (c : X ≃ Fin l)
    (xs : List X) (len : xs.length = l) (N : ℕ) (big : 2 ^ l ≤ N) :
    ∃ f : Finset X ≃ Fin (2 ^ l),
      subsetTable (xs.map fun x ↦ (c x).val) (List.range N) =
        serial f (labelSet (fun x ↦ (c x).val) xs) := by
  letI : Fintype X := Fintype.ofEquiv (Fin l) c.symm
  let bits (s : Finset X) (j : Fin l) : 𝔽₂ := if c.symm j ∈ s then 1 else 0
  let number (s : Finset X) := bitNumber (bits s)
  have test (s : Finset X) (x : X) :
      (number s).val.testBit (c x).val = decide (x ∈ s) := by
    unfold number
    rw [bitNumber_testBit]
    by_cases hx : x ∈ s <;> simp [bits, hx]
  have inj : Function.Injective number := by
    intro s t eq
    ext x
    have hx := test s x
    rw [eq, test] at hx
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hs, ht] at hx ⊢
  have bij : Function.Bijective number := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
    simp only [Fintype.card_finset, Fintype.card_congr c, Fintype.card_fin]
  let f := Equiv.ofBijective number bij
  refine ⟨f, ?_⟩
  rw [subsetTable, List.length_map, len, subset_ids big, serial]
  apply ofFn_map_range
  intro i
  obtain ⟨s, rfl⟩ := f.surjective i
  rw [Equiv.symm_apply_apply]
  exact subset_label_bits (fun x ↦ (c x).val) xs s (number s).val (test s)

end Front
