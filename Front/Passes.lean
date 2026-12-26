import Front.Fast
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FoldCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-! A polynomial number of passes over a long table. Maxima for each pass
are needed only along the actual computation. No workspace bound is claimed. -/
namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {X α β : Type} {n len : X → ℕ}
    {e : X ↪ List Bool} {a : α ↪ List Bool} {b : β ↪ List Bool}

theorem Bounded.scale {w : X → ℕ} (hw : Bounded n len w) (c : ℕ) :
    Bounded n len (fun x => c * w x) :=
  (hw.mul (Narrow.const _ c)).mono fun _ => (Nat.mul_comm _ _).le

def stepArg (xs : List α) (z : β) (step : β → α → β) (i : Fin xs.length) : β × α :=
  ((xs.take i.val).foldl step z, xs[i.val])

theorem Fast.passes {xs : X → List α} {z : X → β} {step : β → α → β}
    {short long : β × α → ℕ} {width volume : X → ℕ}
    (hx : Fast n len e (encList a) xs) (hz : Fast n len e b z)
    (hs : Fast short long (encProd b a) b (fun p => step p.1 p.2))
    (hcount : Narrow n (fun x => (xs x).length))
    (hw : Narrow n width) (hv : Bounded n len volume)
    (args : ∀ x (i : Fin (xs x).length),
      short (stepArg (xs x) (z x) step i) ≤ width x ∧
      long (stepArg (xs x) (z x) step i) ≤ volume x)
    (states : ∀ x, ∀ i ≤ (xs x).length,
      (b (((xs x).take i).foldl step (z x))).length ≤ volume x) :
    Fast n len e b (fun x => (xs x).foldl step (z x)) := by
  have hl := hx.length
  obtain ⟨tx, sx, rx, htx⟩ := hx
  obtain ⟨tz, sz, rz, htz⟩ := hz
  obtain ⟨ts, ss, rs, d, hts⟩ := hs
  obtain ⟨cx, ⟨kx, Qx, _, mx, hmx⟩, _⟩ := Internal.NormalForm.inO rx
  obtain ⟨cz, ⟨kz, Qz, _, mz, hmz⟩, _⟩ := Internal.NormalForm.inO rz
  obtain ⟨cs, ⟨ks, Qs, _, ms, hms⟩, _⟩ := Internal.NormalForm.inO rs
  let time x := cx * (tx x + 1) + cz * (tz x + 1)
  let space x := cx * (sx x + 1) + cz * (sz x + 1)
  let each x := cs * ((volume x + 1) * (width x + 2) ^ d + 1)
  let work x (i : Fin (xs x).length) := cs * (ss (stepArg (xs x) (z x) step i) + 1)
  let peak x := Finset.univ.sup (work x)
  let rest x := 2 * (encList a (xs x)).length + volume x + 1
  have ht (x : X) (i : Fin (xs x).length) :
      cs * (ts (stepArg (xs x) (z x) step i) + 1) ≤ each x := by
    obtain ⟨h1, h2⟩ := args x i
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((hts _).trans
      (Nat.mul_le_mul (Nat.succ_le_succ h2) (Nat.pow_le_pow_left (Nat.add_le_add_right h1 2) d))))
  have hr (x : X) (i : ℕ) (hi : i ≤ (xs x).length) :
      (encProd (encList a) b ((xs x).drop i, ((xs x).take i).foldl step (z x))).length ≤
        rest x := by
    rw [Cslib.Encoding.length_encProd, Nat.add_right_comm]
    exact Nat.succ_le_succ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (length_encList_sublist a (List.drop_sublist i (xs x))))
      (states x i hi))
  obtain ⟨c, k, Q, hQ, m, hm⟩ := Internal.FoldCompiler.foldl
    (encA := a) (encB := b) (encL := encList a)
    (encBA := encProd b a) (encS := encProd (encList a) b)
    (encO := encSilentOption (encProd (encList a) b))
    (list := xs) (init := z) (step := step)
    (t := time) (s := space) (tMax := each) (sMax := peak) (lMax := rest)
    (fun x => (hmx x).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (fun x => (hmz x).mono (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hms
    (fun x i hi => ht x ⟨i, hi⟩)
    (fun x i hi => Finset.le_sup (f := work x) (Finset.mem_univ (⟨i, hi⟩ : Fin (xs x).length))) hr
  have one := (Narrow.one n).bounded len
  have ht0 : Bounded n len time := ((htx.add one).scale cx).add ((htz.add one).scale cz)
  have hround : Bounded n len each :=
    ((((hv.add one).mul ((hw.add (Narrow.two n)).pow d)).add one).scale cs)
  have hr0 : Bounded n len rest := ((hl.scale 2).add hv).add one
  have hrep := ((hround.add hr0).add one).mul (hcount.add (Narrow.one n))
  have total : Bounded n len (fun x => time x + ((xs x).length + 1) * (each x + rest x + 1)) :=
    ht0.add (hrep.mono fun _ => (Nat.mul_comm _ _).le)
  refine ⟨_, (fun x => space x + peak x + rest x + volume x + 1), ⟨c + 1, ?_, ?_⟩, total⟩
  · refine ⟨k, Q, hQ, m, fun x => (hm x).computesInTimeAndSpace.mono ?_ ?_⟩
    · exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    · exact Nat.mul_le_mul (Nat.le_succ _) (by dsimp only; omega)
  · intro x
    have last := states x _ le_rfl
    rw [List.take_length] at last
    exact last.trans ((show volume x ≤ space x + peak x + rest x + volume x + 1 + 1 by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

end Front
