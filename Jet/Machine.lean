import Front.ResultRules
import Front.BranchStepTime
import Front.ExpandTime
import Front.OutputTemplate
import Front.OutputTime

/-! Expose the uniform table machine used inside the proof of the separation.
The construction below is extracted from Front's transfer lemmas up to the point
where they invoke the circuit collapse. -/

namespace Front

open Cslib Cslib.Circuits Cslib.Encoding SumsOfProducts Turing.MultiTapeTM Filter

def HasTableMachine : Prop := ∃ f, TableTime f ∧ DecidesTables f

private theorem machine_of_tables {f : TableInput → Bool} (time : TableTime f)
    (correct : DecidesTables f) : HasTableMachine := ⟨f, time, correct⟩

section
variable {pre : Preprocessor} {f : ProductInput → Bool} {builder : TemplateBuilder}

private theorem machine_of_products (poly : ComputableInPolyTime builder encWidthSetup encTemplate)
    (reduce : ProductTime f) (correct : ProductAgreement builder f) :
    HasTableMachine := by
  apply machine_of_tables (product_pipeline (prepare_time poly) reduce)
  intro p h C off w
  obtain ⟨tree, n, keys, gen, check⟩ := correct h
  have reads : generateSlots (guarded (prepare builder)) (tableInput C off w) =
      (rowLayout keys C).stream h := by
    change expandPlan p (guardPlan ((p,off),C.code)
      (rowPlan ((p,off),C.code) (builder (p,List.range (2 ^ coreBits p))))) = _
    rw [gen, rowPlan_eq, guardPlan_eq, expand_plan]
    rfl
  have head : productHeader (tableInput C off w).1 = (p,p+C.size+1) := by
    have len : C.code.1.length = C.size := Program.length_code C.program
    simp only [productHeader, tableInput, rowCount, len]
  dsimp only
  rw [reads, head]
  have size := productReplies_length (tableInput C off w) ((rowLayout keys C).stream h)
  change _ = productCount p _ at size
  rw [packed_count] at size
  rw [check _ _ size, productModulus_eq, productTotal_eq]

end

section
private theorem machine_of_restoration {builder : TemplateBuilder} {g : Reconstruction}
    (poly : ComputableInPolyTime builder encWidthSetup encTemplate)
    (run : ProductBatch encNat g) (correct : Restores builder g) :
    HasTableMachine :=
  machine_of_products poly (sumTest_time run) correct.agrees

end

section
variable {builder : TemplateBuilder} {g : GateBuilder}

private theorem machine_of_gates (build : ComputableInPolyTime builder encWidthSetup encTemplate)
    (poly : ComputableInPolyTime g encProductSetup encGateCode)
    (budget : LaneBudget (generateGates g)) (ok : GateAgreement builder g) :
    HasTableMachine := by
  have gen : FromProducts encLaneCode (generateGates g) := product_setup (prepareGates_time poly)
  exact machine_of_restoration build (budget.execute gen startWords_time) ok.restores

end

section
variable {builder : TemplateBuilder} {c : RowBuilder}

private theorem machine_of_rows (build : ComputableInPolyTime builder encWidthSetup encTemplate)
    (poly : ComputableInPolyTime c encWidthSetup encRowCode)
    (size : RowSize c) (ok : RowAgreement builder c) :
    HasTableMachine :=
  machine_of_gates build (repeatCode_time poly) size.repeatCode_size.budget ok.gates

end

section
private theorem machine_of_compiler {compile : RowCompiler}
    (poly : ComputableInPolyTime compile encWidthSetup encCompilation)
    (ok : CompilerSpec compile) :
    HasTableMachine := by
  obtain ⟨d,ok⟩ := ok
  unfold encCompilation at poly
  refine machine_of_rows poly.fst' (onValid_time poly.snd') ?_ ?_
  · refine ⟨d, fun p => ?_⟩
    by_cases h : Fits p
    · have yes := (validWidth_iff p).mpr h
      simp only [onValid, yes, if_true, gateLimit, Nat.add_zero, Function.comp_def]
      exact ⟨(ok h).1,(ok h).2.1⟩
    · have no := mt (validWidth_iff p).mp h
      simp [onValid,no]
  · intro p h
    obtain ⟨tree,n,keys,out,gen,run⟩ := (ok h).2.2
    refine ⟨tree,n,keys,out,gen,?_⟩
    simp only [onValid, (validWidth_iff p).mpr h, if_true, Function.comp_def]
    exact run

end

section
private theorem machine_of_compiles {compile : RowCompiler}
    (poly : ComputableInPolyTime compile encWidthSetup encCompilation)
    (ok : Compiles compile) :
    HasTableMachine :=
  machine_of_compiler poly ok.spec

end

section
variable {A : Type} [Inhabited A] {t : Traversal A} {v : A ↪ List Bool} {P : NodeProperty A}
    {limit : ℕ × List ℕ → ℕ} {p : ℕ}

private theorem machine_of_traversal (time : t.Timed v)
    (clock : ComputableInPolyTime limit encWidthSetup encUnary)
    {finish : (ℕ × List ℕ) × A → List Instruction × RowCode}
    (last : ComputableInPolyTime finish (encProd encWidthSetup v) encCompilation)
    (ok : ∀ {p : ℕ} (h : Fits p),
      ∃ (P : NodeProperty A) (e : TermOrder p),
        t.Rules P (coreBits p) ∧
        OutputBound P v (coreBits p) (Nat.log 2 p / 64) (limit (p,List.range (2 ^ coreBits p))) ∧
        visitLimit p (2 ^ coreBits p) ≤ limit (p,List.range (2 ^ coreBits p)) ∧
        ∀ x, AtRoot P e x → CompilesAt h (finish ((p,List.range (2 ^ coreBits p)),x))) :
    HasTableMachine := by
  have program : ComputableInPolyTime (fun z => finish (z,t.run v limit z)) encWidthSetup encCompilation :=
    last.comp (ComputableInPolyTime.id'.prod (t.run_time v limit time clock))
  apply machine_of_compiles program
  intro p h
  obtain ⟨Q,e,rules,bound,budget,final⟩ := ok h
  exact final _ (Traversal.root_sound h e rules bound budget)

end

section
theorem hasTableMachine :
    HasTableMachine := by
  obtain ⟨C,bounds⟩ := core_rows_poly
  refine machine_of_traversal (compilerTraversal_time branchStep branchStep_time)
    (compilationLimit_time C) finishResult_time ?_
  intro p h
  refine ⟨resultGood (coreBits p),outputTermOrder p,compilerTraversal_rules _,
    result_bound h (bounds h),?_,finishResult_eq h⟩
  simp only [compilationLimit,List.length_range]
  exact Nat.le_add_right _ _

end

/-- For each polynomial size cap, decide data existence uniformly, without
assuming any upper bound on the circuit complexity of the source language. -/
theorem Source.readers (S : Source) (s : Polynomial ℕ) : ∃ V, S.readsData s V := by
  obtain ⟨f, time, correct⟩ := hasTableMachine
  have tape : ∃ g, Readable g ∧ ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length →
      ∀ w : List Bool, w.length = certBits x.length →
        (g (x,w) = true ↔ S.tapeCheck s (x,w)) := by
    obtain ⟨run, width, volume⟩ := S.feed_time s
    obtain ⟨N, fits⟩ := eventually_atTop.mp eventually_fits
    refine ⟨_, run.then_fast time width volume, N, fun x large w _ => ?_⟩
    have h := fits (S.width x) (large.trans (S.length_le x))
    let C := S.compiled s x w
    let off := S.headLen s x
    exact (correct h C off w).trans (chunk_valid h C (unpack C off w)).symm
  obtain ⟨g, ⟨T, M, hg, ht⟩, N, test⟩ := tape
  obtain ⟨m, equiv⟩ := eventually_atTop.mp (S.tape_iff s)
  refine ⟨⟨g, T, M, hg, clock_on_guesses ht⟩, max m N, fun x large => ?_⟩
  obtain ⟨hm, hn⟩ := max_le_iff.mp large
  rw [← equiv _ hm x rfl]
  exact exists_congr fun w => and_congr_right (test x hn w)

end Front
