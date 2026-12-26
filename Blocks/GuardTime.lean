import Blocks.Check

namespace Delay

open Complexity

/-- Compare a variable power to a unary bound without writing the full power. -/
theorem pow_le_pdec {ι : Type} {e : ι → Tree} {m k n : ι → ℕ}
    (hm : PTime e m) (hk : PTime e k) (hn : PTime e n) :
    PDec e (fun u ↦ m u ^ k u ≤ n u) :=
  (PDec.lt_pow hn hm hk).not.congr fun _ ↦ not_lt.symm

theorem guard_pdec {ι : Type} {e : ι → Tree} {n m : ι → ℕ} (M : TuringMachine)
    (hn : PTime e n) (hm : PTime e m) : PDec e (fun u ↦ guard M (n u) (m u)) := by
  have h : PDec e (fun u ↦ ∀ i < (n u).succ, ∀ j < m u, seen M (n u) i j → m u ^ i ≤ n u) := by
    refine PDec.ballLT (p := fun (u : ι) i ↦ ∀ j < m u, seen M (n u) i j → m u ^ i ≤ n u)
      hn.succ ?_
    refine PDec.ballLT (p := fun (x : Σ _ : ι, ℕ) j ↦
      seen M (n x.1) x.2 j → m x.1 ^ x.2 ≤ n x.1) hm.weaken ?_
    have hi : PTime (ext (ext e fun _ ↦ ℕ) fun _ ↦ ℕ) (fun x ↦ x.1.2) := PTime.var.weaken
    have hj : PTime (ext (ext e fun _ ↦ ℕ) fun _ ↦ ℕ) (fun x ↦ x.2) := PTime.var
    exact (M.pdec_outputs (hi.pair hj).encode (.const [true]) hn.weaken.weaken).imp
      (pow_le_pdec hm.weaken.weaken hi hn.weaken.weaken)
  exact h.congr fun _ ↦ by simp only [guard, Nat.lt_succ_iff]

end Delay
