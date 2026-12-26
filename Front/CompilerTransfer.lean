import Front.ValidWidth

namespace Front
open Cslib Cslib.Encoding Turing.MultiTapeTM SumsOfProducts

abbrev RowCompiler := ℕ × List ℕ → List Instruction × RowCode
def encCompilation := encProd encTemplate encRowCode

/-- One generator can share all the choices of order and routing between
the two outputs. The size and agreement proof is only needed on valid widths. -/
def CompilerSpec (compile : RowCompiler) : Prop :=
  ∃ d : ℕ, ∀ {p : ℕ} (h : Fits p),
    let pair := compile (p, List.range (2 ^ coreBits p))
    pair.2.length ≤ (p+2)^d ∧ RowWidth (2 ^ coreBits p * (p+2)^d) pair.2 ∧
    ∃ (tree : CoreSchedule p) (n : ℕ) (keys : tree.network.Key ≃ Fin n)
        (out : CoreWords p ≃ Fin (2 ^ coreBits p)),
      pair.1 = rowTemplate h keys ∧ tree.network.Implements pair.2 keys out

theorem transfer_of_compiler {compile : RowCompiler}
    (poly : ComputableInPolyTime compile encWidthSetup encCompilation)
    (ok : CompilerSpec compile) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  obtain ⟨d,ok⟩ := ok
  unfold encCompilation at poly
  refine transfer_of_rows poly.fst' (onValid_time poly.snd') ?_ ?_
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

end Front
