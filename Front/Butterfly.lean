import Front.RankSum
import Mathlib

/-! Single-coordinate updates for the subset transforms in Lemma 5.1.
The input to an update is always the preceding layer. -/
namespace Front
open Finset

variable {X R : Type} [DecidableEq X] [CommRing R]

def layer (c : R) (i : X) (f : Finset X → R) (U : Finset X) : R :=
  if i ∈ U then f U + c * f (U.erase i) else f U

def runLayers (c : R) (l : List X) (f : Finset X → R) : Finset X → R :=
  l.foldl (fun g i => layer c i g) f

theorem undo_layer (c : R) (i : X) (f : Finset X → R) :
    layer (-c) i (layer c i f) = f := by
  funext U
  by_cases h : i ∈ U <;> simp [layer, h]

theorem undo_layers (c : R) (l : List X) (f : Finset X → R) :
    runLayers (-c) l.reverse (runLayers c l f) = f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons]
    change runLayers (-c) (l.reverse ++ [i]) (runLayers c l (layer c i f)) = f
    have eq (g : Finset X → R) : runLayers (-c) (l.reverse ++ [i]) g =
        layer (-c) i (runLayers (-c) l.reverse g) := by
      simp [runLayers, List.foldl_append]
    rw [eq, ih, undo_layer]

end Front
