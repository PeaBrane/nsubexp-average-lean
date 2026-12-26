import Front.LeafProgramTime
import Front.FrameBounds
import Front.FrameTime
import Front.FrameEval

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Run the first circuit with the second input saved, then the second
with the first output saved. The two circuits may have different depths. -/
def beside (m k : ℕ) (xs ys : RowCode) :=
  frameRows 0 k xs ++ frameRows m 0 ys

theorem beside_length (m k : ℕ) (xs ys : RowCode) :
    (beside m k xs ys).length = xs.length + ys.length := by
  rw [beside, List.length_append, frameRows_length, frameRows_length]

variable {n m k t : ℕ} {xs ys : RowCode}

theorem Wired.beside (h : Wired n xs m) (g : Wired k ys t) :
    Wired (n+k) (Front.beside m k xs ys) (m+t) := by
  have first := h.frame 0 k
  have second := g.frame m 0
  simp only [Nat.zero_add] at first
  simp only [Nat.add_zero] at second
  exact first.append second

theorem RowWidth.beside {w u : ℕ} (h : RowWidth w xs) (g : RowWidth u ys)
    (hm : m ≤ w) (hk : k ≤ u) :
    RowWidth (w+u) (Front.beside m k xs ys) := by
  have first := h.frame 0 k
  have second := g.frame m 0
  simp only [Nat.zero_add] at first
  simp only [Nat.add_zero] at second
  exact (first.mono (Nat.add_le_add le_rfl hk)).append (second.mono (Nat.add_le_add hm le_rfl))

theorem Wired.beside_eval (h : Wired n xs m) (g : Wired k ys t)
    {R : Type} [CommRing R] (v x y : ℕ → R) (hx : ∀ i < n, v i = x i)
    (hy : ∀ i < k, v (n+i) = y i) :
    let z := evalRow (Front.beside m k xs ys) v
    (∀ i < m, z i = evalRow xs x i) ∧ (∀ i < t, z (m+i) = evalRow ys y i) := by
  have first := h.frame_eval 0 k v x (by simpa only [Nat.zero_add] using hx)
  simp only [Nat.zero_add] at first
  have second := g.frame_eval m 0 (evalRow (frameRows 0 k xs) v) y
    (fun i hi => (first.2.2 i hi).trans (hy i hi))
  simp only [Front.beside, evalRow_append]
  exact ⟨fun i hi => (second.1 i hi).trans (first.2.1 i hi), second.2.1⟩

variable {A : Type} {a : A ↪ List Bool} {f g : A → ℕ} {left right : A → RowCode}

theorem beside_time (hf : ComputableInPolyTime f a encUnary)
    (hg : ComputableInPolyTime g a encUnary)
    (hl : ComputableInPolyTime left a encRowCode) (hr : ComputableInPolyTime right a encRowCode) :
    ComputableInPolyTime (fun z => beside (f z) (g z) (left z) (right z)) a encRowCode :=
  appendRows_time (frameRows_time.comp (((const 0).prod hg).prod hl))
    (frameRows_time.comp ((hf.prod (const 0)).prod hr))

end Front
