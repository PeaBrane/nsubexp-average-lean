import Front.Link
import Front.Sim
import Front.TimeClass
import Front.Small
import Blocks.Transfer

/-! Move the collapse hypothesis into Frontier and return to the
single delayed language of the Shared machine model. -/

namespace Front

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Logic.PL Filter

theorem collapse_of_shared (h : _root_.Complexity.NEXP ⊆ _root_.Complexity.NC 1) :
    Collapse := by
  intro L hL
  have ht := frontier_nexp_subset (fun ht => shared_outputs ht)
  obtain ⟨d, hd⟩ := SumsOfProducts.shared_nc_one (h (ht hL))
  exact nc_one_of_eventually_ofDepth (L := L) (d := d) hd

theorem separation_of_frontier (hard : ¬ Collapse) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  apply Delay.nsubexp_of_nexp
  by_contra! all
  exact hard (collapse_of_shared fun L hL => all L hL)

theorem transfer_of_cover {S : Source} (cover : S.Covered S.test) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 :=
  separation_of_frontier (S.noncollapse cover)

end Front
