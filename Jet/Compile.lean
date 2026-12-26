import Jet.WordTypes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-! Uniform compilation of the chain on dense coordinates.
The machine looks up binary variable names in the prefix and uses only unary positions
for the instruction arguments, including the extra position for absent names. -/

namespace Jet.Chain
open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRounds := encList (encProd encNat encNat)
private abbrev encOpPair := encProd encUnary encUnary

private theorem names_time : ComputableInPolyTime names encRounds (encList encNat) := by
  unfold names
  exact flatMapWithInput (f := fun _ (p : ℕ × ℕ) ↦ [p.1, p.2]) id' (by fun_prop)

/-- The first occurrence, with list length as the default for a missing name. -/
theorem code_time : ComputableInPolyTime
    (fun p : List (ℕ × ℕ) × ℕ ↦ (names p.1).idxOf p.2)
    (encProd (encList (encProd encNat encNat)) encNat) encUnary :=
  idxOfWithInput (names_time.comp (fst encRounds encNat)) (snd encRounds encNat)

private theorem rounds_time : ComputableInPolyTime PrenexCNF.rounds encPrenexCNF encRounds := by
  unfold encRounds
  fun_prop

private def varCount (q : PrenexCNF) := (names q.rounds).length + 1

private theorem varCount_time : ComputableInPolyTime varCount encPrenexCNF encUnary :=
  unary_add' (length_list' (names_time.comp rounds_time)) (const 1)

private theorem clauses_time :
    ComputableInPolyTime (fun q : PrenexCNF ↦ q.matrix.length) encPrenexCNF encUnary := by
  have h : ComputableInPolyTime PrenexCNF.matrix encPrenexCNF encCNF := by fun_prop
  exact (length_list (encList (encProd encNat encBool))).comp h

/-- The width includes the default variable and one coordinate per matrix clause. -/
theorem arity_time : ComputableInPolyTime arity encPrenexCNF encUnary :=
  unary_add' varCount_time clauses_time

private def quantWords (q : PrenexCNF) : Instructions :=
  q.rounds.flatMap fun p ↦
    [(0, (names q.rounds).idxOf p.1), (1, (names q.rounds).idxOf p.2)]

private theorem quantWords_time : ComputableInPolyTime quantWords encPrenexCNF encInstructions := by
  have rs := rounds_time.comp (fst encPrenexCNF (encProd encNat encNat))
  have pair := snd encPrenexCNF (encProd encNat encNat)
  have hx := code_time.comp (rs.prod ((fst encNat encNat).comp pair))
  have hy := code_time.comp (rs.prod ((snd encNat encNat).comp pair))
  unfold quantWords
  exact flatMapWithInput (f := fun (q : PrenexCNF) (p : ℕ × ℕ) ↦
    [(0, (names q.rounds).idxOf p.1), (1, (names q.rounds).idxOf p.2)]) rounds_time
    ((cons encOpPair).comp (((const 0).prod hx).prod
      ((cons encOpPair).comp (((const 1).prod hy).prod (const [])))))

private def clauseWords (tag : ℕ) (q : PrenexCNF) : Instructions :=
  (List.range q.matrix.length).map fun i ↦ (tag, varCount q + i)

private theorem clauseWords_time (tag : ℕ) :
    ComputableInPolyTime (clauseWords tag) encPrenexCNF encInstructions :=
  listTabulate (g := fun q i ↦ (tag, varCount q + i)) clauses_time
    ((const tag).prod (unary_add' (varCount_time.comp (fst encPrenexCNF encUnary))
      (snd encPrenexCNF encUnary)))

private def linWords (q : PrenexCNF) : Instructions :=
  (List.range (varCount q)).map (fun i ↦ (2, i)) ++ clauseWords 2 q

private theorem linWords_time : ComputableInPolyTime linWords encPrenexCNF encInstructions := by
  have h : ComputableInPolyTime (fun q ↦ (List.range (varCount q)).map (fun i ↦ (2, i)))
      encPrenexCNF encInstructions :=
    listTabulate (g := fun _ i ↦ (2, i)) varCount_time ((const 2).prod (snd encPrenexCNF encUnary))
  exact (listAppend encOpPair).comp (h.prod (clauseWords_time 2))

-- One linearization block before each binder, and a final block even for the empty prefix.
private def interleave (ls os : Instructions) : Instructions :=
  (os.flatMap fun o ↦ ls ++ [o]) ++ ls

private theorem interleave_time {α : Type} {enc : α ↪ List Bool} {ls os : α → Instructions}
    (hl : ComputableInPolyTime ls enc encInstructions)
    (ho : ComputableInPolyTime os enc encInstructions) :
    ComputableInPolyTime (fun x ↦ interleave (ls x) (os x)) enc encInstructions := by
  have block : ComputableInPolyTime (fun p : α × (ℕ × ℕ) ↦ ls p.1 ++ [p.2])
      (encProd enc encOpPair) encInstructions :=
    (listAppend encOpPair).comp ((hl.comp (fst enc encOpPair)).prod
      ((cons encOpPair).comp ((snd enc encOpPair).prod (const []))))
  exact (listAppend encOpPair).comp
    ((flatMapWithInput (f := fun x o ↦ ls x ++ [o]) ho block).prod hl)

private theorem schedule_eq {V : Type} {u : ℕ} (idx : Fin u ≃ V) (xs : List V)
    (os : List (Stage V)) :
    instructions idx (schedule xs os) =
      interleave (instructions idx (lins xs)) (instructions idx os) := by
  induction os with
  | nil => simp [schedule, instructions, interleave]
  | cons o os ih =>
    rw [schedule]
    simp only [instructions, interleave] at ih
    simp only [instructions, interleave, List.map_append, List.map_cons, ih, List.flatMap_cons,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem lin_eq (q : PrenexCNF) :
    instructions (index q) (lins (coords q)) = linWords q := by
  simp only [instructions, lins, coords, linWords, clauseWords, List.map_append,
    ← List.map_coe_finRange_eq_range, List.map_map] <;> rfl

private theorem binders_eq (q : PrenexCNF) :
    instructions (index q) ((quantifiers q.rounds).map liftStage ++
      (List.finRange q.matrix.length).map (fun i ↦ (.all, Sum.inr i))) =
      quantWords q ++ clauseWords 1 q := by
  simp only [instructions, quantifiers, quantWords, clauseWords, List.map_append,
    ← List.map_coe_finRange_eq_range, List.map_map, List.map_flatMap, List.map_cons,
    List.map_nil] <;> rfl

/-- Compilation requires no well-formedness condition on the input formula. -/
theorem instructions_time : ComputableInPolyTime
    (fun q ↦ instructions (index q) (stages q)) encPrenexCNF encInstructions := by
  simp only [stages, clauseStages, schedule_eq, lin_eq, binders_eq]
  exact interleave_time linWords_time
    ((listAppend encOpPair).comp (quantWords_time.prod (clauseWords_time 1)))

end Jet.Chain
