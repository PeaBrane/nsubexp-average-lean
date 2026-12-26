import Jet.Dense
import Jet.PadClause
import Jet.ChainTest
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.ThreeCNF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TQBF.Closed
import CslibFrontier.Tactic.PolyTime

/-! Closed three-CNF instances from Frontier's polynomial-time reduction.
Only the quantified formula and its syntactic validity bit need be generated.
Large binary variable names do not enter the dimension of the chain. -/
namespace Jet.Chain
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Cslib.Encoding

abbrev Vars (q : PrenexCNF) := Fin ((names q.rounds).length + 1)
abbrev Clauses (q : PrenexCNF) := Fin q.matrix.length
abbrev Coord (q : PrenexCNF) := Vars q ⊕ Clauses q

def coords (q : PrenexCNF) : List (Coord q) :=
  (List.finRange _).map Sum.inl ++ (List.finRange _).map Sum.inr

def dim (q : PrenexCNF) := 2 * q.rounds.length + 1 + q.matrix.length

theorem coords_length (q : PrenexCNF) : (coords q).length = dim q := by
  simp [coords,dim,names_length]

theorem coords_cover (q : PrenexCNF) (i : Coord q) : i ∈ coords q := by
  cases i <;> simp [coords]

def stages (q : PrenexCNF) : List (Stage (Coord q)) :=
  clauseStages (coords q) (List.finRange q.matrix.length) (quantifiers q.rounds)

def gate (q : PrenexCNF) : Bool :=
  decide (QBF.rounds q.rounds (QBF.ofCNF q.matrix)).Closed &&
    q.matrix.all (fun c => decide (0 < c.length) && decide (c.length ≤ 3))

theorem gate_iff (q : PrenexCNF) :
    gate q = true ↔ (QBF.rounds q.rounds (QBF.ofCNF q.matrix)).Closed ∧
      ∀ c ∈ q.matrix, 0 < c.length ∧ c.length ≤ 3 := by
  simp [gate]

theorem gate_time : ComputableInPolyTime gate encPrenexCNF encBool := by
  have closed : ComputableInPolyTime (fun q : PrenexCNF =>
      decide (QBF.rounds q.rounds (QBF.ofCNF q.matrix)).Closed) encPrenexCNF encBool :=
    TQBF.computableInPolyTime_decide_closed.comp
      (show ComputableInPolyTime (fun q : PrenexCNF => QBF.rounds q.rounds (QBF.ofCNF q.matrix))
        encPrenexCNF encQBF from by fun_prop)
  unfold gate
  fun_prop

theorem stages_length (q : PrenexCNF) :
    (stages q).length = dim q + (2 * q.rounds.length + q.matrix.length) * (dim q + 1) := by
  rw [stages,clause_length,coords_length,quantifiers_length,List.length_finRange]

variable {K : Type} [Field K]

def last (q : PrenexCNF) : Fn (Coord q) K :=
  terminal (padCNF (code q.rounds) q.matrix)

theorem stages_bounded (q : PrenexCNF) {s : ℕ} (room : max 4 (2 * dim q) + dim q ≤ s) :
    Bounded (last q : Fn (Coord q) K) s (stages q) := by
  have enough : max 4 (2 * (coords q).length) + (coords q).length ≤ s := by
    rwa [coords_length]
  exact (schedule_bounded (coords q) (coords_cover q)
    (terminal_degree (K := K) (padCNF (code q.rounds) q.matrix)) enough
    ((quantifiers q.rounds).map liftStage ++
      (List.finRange q.matrix.length).map (fun c => (.all,Sum.inr c)))).1

variable [CharP K 2]

theorem root_correct (q : PrenexCNF) (ok : gate q = true) :
    run (last q : Fn (Coord q) K) (stages q) (embed (fun _ => false)) =
      if (QBF.rounds q.rounds (QBF.ofCNF q.matrix)).eval (fun _ => false) then 1 else 0 := by
  have valid := ((gate_iff q).mp ok).2
  unfold last stages
  rw [clause_eval _ _ _ (by simp) _ _]
  rw [dense_eval q.rounds (QBF.ofCNF q.matrix) _ (pad_eval (code q.rounds) q.matrix valid)]
  rfl

theorem mem_iff_root (K : Type) [Field K] [CharP K 2] (q : PrenexCNF) :
    q ∈ TQBFThreeCNF ↔ gate q = true ∧
      run (last q : Fn (Coord q) K) (stages q) (embed (fun _ => false)) = 1 := by
  rw [mem_TQBFThreeCNF,mem_TQBFCNF,mem_TQBF]
  constructor
  · rintro ⟨⟨closed,yes⟩,width⟩
    have ok : gate q = true := by
      refine (gate_iff q).mpr ⟨closed,fun c hc => ⟨?_,width c hc⟩⟩
      cases c with
      | nil => exact (Bool.false_ne_true ((rounds_empty q.rounds q.matrix hc _).symm.trans yes)).elim
      | cons => exact Nat.succ_pos _
    exact ⟨ok,by rw [root_correct q ok,yes]; rfl⟩
  · rintro ⟨ok,root⟩
    obtain ⟨closed,width⟩ := (gate_iff q).mp ok
    refine ⟨⟨closed,?_⟩, fun c hc => (width c hc).2⟩
    rw [root_correct q ok] at root
    split at root
    · assumption
    · exact (zero_ne_one root).elim

/-- Use an independent closed instance per input. Only the reduction and the
syntactic checks are asserted to run in polynomial time. -/
theorem pspace_roots (K : Type) [Field K] [CharP K 2] {α : Type} {E : α ↪ List Bool}
    {L : Set α} (hL : L ∈ PSPACE E) :
    ∃ r : α → PrenexCNF, ComputableInPolyTime r E encPrenexCNF ∧
      ComputableInPolyTime (fun x => gate (r x)) E encBool ∧
      ∀ x, x ∈ L ↔ gate (r x) = true ∧
        run (last (r x) : Fn (Coord (r x)) K) (stages (r x)) (embed (fun _ => false)) = 1 := by
  obtain ⟨r,poly,ok⟩ := TQBFThreeCNF_pspaceHard E L hL
  exact ⟨r,poly,gate_time.comp poly,fun x => (ok x).trans (mem_iff_root K _)⟩

end Jet.Chain
