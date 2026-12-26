import Jet.SampledCheck
import Jet.PassDepth

/-! A finite suffix certificate checks the proposed tuple on the entire
sample of a single accepted table. Hardness is used only in the proof. -/
namespace Jet.Chain
open Cslib MCSP

variable {w m d s D h : ℕ} {V : Type} [DecidableEq V]
  {hw : w ≠ 0} {W : Tester} {ops : List (Stage V)} {f : Fn V (BinaryField w)}

def Passes (W : Tester) (h : ℕ) (hw : w ≠ 0) (sites : Fin (s+1) ↪ BinaryField w)
    (f : Fn V (BinaryField w)) (ops : List (Stage V)) (m d : ℕ)
    (T : List Bool) (claim : ℕ → Fn V (BinaryField w)) (x : Point V (BinaryField w)) : Prop :=
  W.accepts h T ∧ (∀ j ≤ m, LocalDepth hw (claim j) d) ∧
    ∀ z, (test f ops claim (atSites sites ops claim)).accepts m x
      ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
        (sample (W.bits h) (m*w) (tableFunction (W.bits h) T) z))

theorem passes_sound {sites : Fin (s+1) ↪ BinaryField w} (hard : W.hard h D)
    (bounded : Bounded f s ops) (suffix : m ≤ ops.length) (len : m ≤ s)
    (large : 8 * s ^ 2 ≤ Fintype.card (BinaryField w)) (terminal : LocalDepth hw f d)
    (room : testCost w s m d + reconCost (W.bits h) (m*w) ≤ D)
    {T : List Bool} {claim : ℕ → Fn V (BinaryField w)} {x : Point V (BinaryField w)}
    (ok : Passes W h hw sites f ops m d T claim x) : claim m x = truth f ops m x := by
  classical
  obtain ⟨valid,low,all⟩ := ok
  obtain ⟨g,⟨C,depth,ev⟩,iff⟩ := test_checks sites claim suffix terminal low x
  have margin := (Nat.add_le_add_right depth _).trans room
  have count := Tester.sample_count (m := m) hard valid (test f ops claim (atSites sites ops claim))
    x (BinaryField.equivBits hw).toEquiv C margin
    (fun y hy => (iff y).mp ((ev y).symm.trans hy))
    (fun z => (ev _).trans ((iff _).mpr (all z)))
  by_contra bad
  exact (suffix_soundness bounded claim (atSites sites ops claim) suffix len large
    (fun j _ => atSites_degree sites ops claim j) bad).not_gt count

/-- The same table and tuple work for all inputs to this suffix. -/
theorem passes_complete (hw : w ≠ 0) (sites : Fin (s+1) ↪ BinaryField w)
    (has : ∃ T, W.accepts h T) (bounded : Bounded f s ops) (suffix : m ≤ ops.length)
    (fits : ∀ i ≤ m, LocalDepth hw (truth f ops i) d) :
    ∃ T claim, ∀ x, Passes W h hw sites f ops m d T claim x ∧
      claim m x = truth f ops m x := by
  obtain ⟨T,ok⟩ := has
  exact ⟨T,truth f ops,fun x => ⟨⟨ok,fits,fun _ => honest_sites sites bounded suffix x _⟩,rfl⟩⟩

end Jet.Chain
