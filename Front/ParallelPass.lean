import Front.ParallelRead
import Front.Passes

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM

variable {A S : Type} (a : A ↪ List Bool) (s : S ↪ List Bool)

def passWidth (v : List A × S) :=
  (s v.2).length + listMax (fun x => (a x).length) v.1 +
    Nat.log2 (v.1.length + v.1.length + 1)

def passVolume (v : List A × S) := (encProd (encList a) s v).length

/-- A single parallel pass where each cell reads one other cell. -/
theorem oneReadPass (fallback : A) {index : S × A → ℕ}
    (hi : ComputableInPolyTime index (encProd s a) encNat)
    {combine : A × A → A} (hc : ComputableInPolyTime combine (encProd a a) a) :
    Fast (passWidth a s) (passVolume a s) (encProd (encList a) s) (encList a)
      (fun v => v.1.map fun x => combine (x, v.1.getD (index (v.2,x)) fallback)) := by
  have inp : Bounded (passWidth a s) (passVolume a s) (passVolume a s) :=
    ⟨0, fun _ => by rw [pow_zero, mul_one]; omega⟩
  have left : Fast (passWidth a s) (passVolume a s) (encProd (encList a) s)
      (encList a) Prod.fst :=
    ⟨_, _, (ComputableInDegree.fst (encList a) s).inO_one, inp⟩
  have right : Fast (passWidth a s) (passVolume a s) (encProd (encList a) s)
      s Prod.snd :=
    ⟨_, _, (ComputableInDegree.snd (encList a) s).inO_one, inp⟩
  have wp : Narrow (passWidth a s) (fun v => (s v.2).length) :=
    ⟨1, fun _ => by simp only [pow_one, passWidth]; omega⟩
  have wx : Narrow (passWidth a s) (fun v => listMax (fun x => (a x).length) v.1) :=
    ⟨1, fun _ => by simp only [pow_one, passWidth]; omega⟩
  have lg : Narrow (passWidth a s) (fun v => Nat.log2 (v.1.length + v.1.length + 1)) :=
    ⟨1, fun _ => by simp only [pow_one, passWidth]; omega⟩
  exact right.oneRead left left wp wx wx lg lg fallback hi hc

/-- The entire computation is charged for each pass, so only the number
of passes and record widths must be small. -/
theorem passes_preserving_size {X : Type} {n len : X → ℕ} {e : X ↪ List Bool}
    {xs : X → List A} {params : X → List S} {step : List A → S → List A}
    (run : Fast n len e (encList a) xs) (args : Fast n len e (encList s) params)
    (wx : Narrow n (fun v => listMax (fun x => (a x).length) (xs v)))
    (ws : Narrow n (fun v => listMax (fun y => (s y).length) (params v)))
    (count : Narrow n (fun v => (params v).length))
    (lg : Narrow n (fun v => Nat.log2 ((xs v).length + (xs v).length + 1)))
    (impl : Fast (passWidth a s) (passVolume a s) (encProd (encList a) s) (encList a)
      (fun v => step v.1 v.2))
    (size : ∀ ts ys, (encList a (List.foldl step ys ts)).length ≤ (encList a ys).length)
    (same : ∀ ts ys, (List.foldl step ys ts).length = ys.length)
    (width : ∀ ts ys, listMax (fun x => (a x).length) (List.foldl step ys ts) ≤
      listMax (fun x => (a x).length) ys) :
    Fast n len e (encList a) (fun v => (params v).foldl step (xs v)) := by
  have vol := (((run.length.add run.length).add ((Narrow.one n).bounded len)).add
    (ws.bounded len))
  refine args.passes run impl count ((ws.add wx).add lg) vol ?_ ?_
  · intro v i
    have w := le_listMax (f := fun y => (s y).length)
      (List.getElem_mem (l := params v) i.isLt)
    simp only [stepArg, passWidth, passVolume, same, Cslib.Encoding.length_encProd]
    have sz := size ((params v).take i.val) (xs v)
    refine ⟨Nat.add_le_add_right (Nat.add_le_add w (width _ _)) _, ?_⟩
    omega
  · intro v i _
    exact (size _ _).trans (by omega)

end Front
