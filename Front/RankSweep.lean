import Front.RankGates

namespace Front

abbrev RankFile (X R : Type) := RankSlot (Finset X) → R

def bank {X R : Type} (v : RankFile X R) (b : Fin 6) : Finset X → R :=
  fun s => v (b,s)

variable {X R : Type} [DecidableEq X] [CommRing R]

def sweepFile (neg : Bool) (xs : List X) (v : RankFile X R) : RankFile X R :=
  (xs.map (rankSweep neg)).foldl (fun y g a => evalIndexed y (g a)) v

theorem sweepFile_append (neg : Bool) (xs : List X) (i : X) (v : RankFile X R) :
    sweepFile neg (xs ++ [i]) v =
      fun a => evalIndexed (sweepFile neg xs v) (rankSweep neg i a) := by
  simp [sweepFile, List.foldl_append]

theorem sweepFile_keep (neg : Bool) (xs : List X) (v : RankFile X R)
    (b : Fin 6) (left : b ≠ 3) (right : b ≠ 4) :
    bank (sweepFile neg xs v) b = bank v b := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    rw [sweepFile_append, ← ih]
    funext s
    simp [bank, rankSweep, rankButterfly, left, right, carry, evalIndexed, ringOp]

theorem sweepFile_left (neg : Bool) (xs : List X) (v : RankFile X R) :
    bank (sweepFile neg xs v) 3 =
      runLayers (if neg then -1 else 1) xs (bank v 3) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    rw [sweepFile_append]
    have app (c : R) (f : Finset X → R) :
        runLayers c (xs ++ [i]) f = layer c i (runLayers c xs f) := by
      simp [runLayers, List.foldl_append]
    rw [app, ← ih]
    funext s
    cases neg <;> by_cases h : i ∈ s <;>
      simp [bank, rankSweep, rankButterfly, layer, h, carry, evalIndexed, ringOp, sub_eq_add_neg]

theorem sweepFile_right (xs : List X) (v : RankFile X R) :
    bank (sweepFile false xs v) 4 = runLayers 1 xs (bank v 4) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs i ih =>
    rw [sweepFile_append]
    have app (c : R) (f : Finset X → R) :
        runLayers c (xs ++ [i]) f = layer c i (runLayers c xs f) := by
      simp [runLayers, List.foldl_append]
    rw [app, ← ih]
    funext s
    by_cases h : i ∈ s <;>
      simp [bank, rankSweep, rankButterfly, layer, h, carry, evalIndexed, ringOp]

end Front
