import Front.LeafCompiler

namespace Front
open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

def rankPart (xs : List X) (A B : Finset X → R) (k i : ℕ) : Finset X → R :=
  runLayers (-1 : R) xs (fun T => upRank xs A i T * upRank xs B (k - i) T)

theorem rankPart_sum (xs : List X) (A B : Finset X → R) (k : ℕ) (T : Finset X) :
    ∑ i ∈ range (k + 1), rankPart xs A B k i T = downRank xs A B k T := by
  rw [Finset.sum_range]
  unfold rankPart
  rw [← layers_sum_map]
  unfold downRank rankProduct
  simp only [Finset.sum_range]

def rankPairs (m : ℕ) :=
  (List.range (m+1)).flatMap fun k => (List.range (k+1)).map fun i => (k,i)

def rankCharge (xs : List X) (A B : Finset X → R) (T : Finset X) (p : ℕ × ℕ) : R :=
  if T.card = p.1 then rankPart xs A B p.1 p.2 T else 0

private theorem sum_map_range (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_flatten_map {A B : Type} (xs : List A) (f : A → List B) (g : B → R) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- A single accumulator suffices for all output ranks. -/
theorem rankCharge_sum (xs : List X) (A B : Finset X → R) (m : ℕ)
    (T : Finset X) (h : T.card ≤ m) :
    ((rankPairs m).map (rankCharge xs A B T)).sum = downRank xs A B T.card T := by
  rw [rankPairs, sum_flatten_map, sum_map_range, Finset.sum_eq_single T.card]
  · simp only [List.map_map, Function.comp_def, rankCharge, ite_true]
    rw [sum_map_range, rankPart_sum]
  · intro k _ ne
    simp [List.map_map, Function.comp_def, rankCharge, Ne.symm ne]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim

end Front
