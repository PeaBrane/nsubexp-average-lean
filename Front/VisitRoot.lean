import Front.VisitClock
import Front.RootInput
import Front.VisitInduction
import Front.FiniteCompiler

namespace Front
open Cslib Cslib.Encoding SumsOfProducts Turing.MultiTapeTM

variable {A : Type} [Inhabited A] {t : Traversal A} {v : A ↪ List Bool} {P : NodeProperty A}
    {limit : ℕ × List ℕ → ℕ} {p : ℕ}

abbrev TermOrder (p : ℕ) := ChunkTerm (blockCount p) ≃ Fin (2 ^ termWidth (blockCount p))

def AtRoot (P : NodeProperty A) (e : TermOrder p) (x : A) :=
  P (d := Nat.log 2 p / 64) (Equiv.refl (Fin (blockCount p))) (Equiv.refl (Fin (coreLen p)))
    e (fun _ => Finset.univ) x

theorem Traversal.root_sound (h : Fits p) (e : TermOrder p)
    (rules : t.Rules P (coreBits p))
    (bound : OutputBound P v (coreBits p) (Nat.log 2 p / 64) (limit (p,List.range (2 ^ coreBits p))))
    (budget : visitLimit p (2 ^ coreBits p) ≤ limit (p,List.range (2 ^ coreBits p))) :
    AtRoot P e (t.run v limit (p,List.range (2 ^ coreBits p))) := by
  have bits : coreBits p ≤ p :=
    (Nat.mul_le_mul_left (blockCount p) h.room).trans
      (h.words.trans (Nat.sub_le p (blockCount p ^ 2)))
  have height := (Nat.div_le_self (Nat.log 2 p) 64).trans (Nat.log_le_self 2 p)
  obtain ⟨good,safe⟩ := eval_sound rules bound budget height bits (Nat.log 2 p / 64)
    (Equiv.refl (Fin (blockCount p))) (Equiv.refl (Fin (coreLen p))) e
    (fun _ => Finset.univ) (by unfold termWidth; omega) (fun _ => by simp)
    (root_room h) le_rfl le_rfl
  rw [← rootNode_spec h e] at good safe
  rw [run_eq _ _ _ _ safe]
  exact good

/-- Reduce the remaining compiler construction to local list operations,
a bound on the produced data, and their meaning at a node. -/
theorem transfer_of_traversal (time : t.Timed v)
    (clock : ComputableInPolyTime limit encWidthSetup encUnary)
    {finish : (ℕ × List ℕ) × A → List Instruction × RowCode}
    (last : ComputableInPolyTime finish (encProd encWidthSetup v) encCompilation)
    (ok : ∀ {p : ℕ} (h : Fits p),
      ∃ (P : NodeProperty A) (e : TermOrder p),
        t.Rules P (coreBits p) ∧
        OutputBound P v (coreBits p) (Nat.log 2 p / 64) (limit (p,List.range (2 ^ coreBits p))) ∧
        visitLimit p (2 ^ coreBits p) ≤ limit (p,List.range (2 ^ coreBits p)) ∧
        ∀ x, AtRoot P e x → CompilesAt h (finish ((p,List.range (2 ^ coreBits p)),x))) :
    ∃ L ∈ Delay.NSUBEXP, L ∉ _root_.Complexity.NC 1 := by
  have program : ComputableInPolyTime (fun z => finish (z,t.run v limit z)) encWidthSetup encCompilation :=
    last.comp (ComputableInPolyTime.id'.prod (t.run_time v limit time clock))
  apply transfer_of_compiles program
  intro p h
  obtain ⟨Q,e,rules,bound,budget,final⟩ := ok h
  exact final _ (Traversal.root_sound h e rules bound budget)

end Front
